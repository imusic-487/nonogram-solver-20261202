// Nonogram solver: exact line DP over per-cell domains + generalized arc
// consistency (GAC) propagation + depth-first search over line placements.
//
// Own design, written from scratch for this bounty.
//
// Why domains, not just fixed cells: on these random dense puzzles a line
// has thousands of placements and fixing cells one by one barely propagates.
// A cell's domain is the set of values it can still take (EMPTY, FILLED or
// both), derived from every line's placement set. The line DP, run with the
// current domains, returns for each cell which values still occur in some
// consistent placement; intersecting those back into the domains is arc
// consistency over the line constraints. It catches joint infeasibility
// (e.g. no placement of the next row fits the columns' domains) that
// fixed-cell propagation misses entirely, so wrong branches die in one
// propagation instead of after a deep search.
//
// Search: when propagation stalls, branch on the line with the fewest
// consistent placements and try each placement in turn (explicit stack,
// grid snapshots). All budgets are counted in work units (propagations /
// search nodes), never wall-clock time, so two runs write identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Domain bitmasks: 1 = EMPTY possible, 2 = FILLED possible, 3 = both.
const DOM_EMPTY = 1;
const DOM_FILLED = 2;
const DOM_BOTH = 3;

const SOLVED = 0;
const STUCK = 1;
const CONTRADICTION = 2;

// Deterministic work budgets (no clock is ever read). These bound the
// total work so a full 10-puzzle run stays well inside the 60s limit
// even when some puzzles exhaust their search.
const MAX_NODES_PER_PUZZLE = 2000;
const MAX_PROPAGATIONS_TOTAL = 10000;
// A line with at most this many placements is branched on by enumerating
// them all; above it, branch on a single open cell instead (branching
// factor 2) so a huge placement count cannot blow up the search tree.
const BRANCH_ENUM_CAP = 4096;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l: string): number[] => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// ---------------------------------------------------------------------------
// Line solver over per-cell domains.
// dom[i] in {1, 2, 3}. A placement is consistent when every cell's value
// is in its domain and the block lengths match the clue.
// ---------------------------------------------------------------------------
class LineSolver {
  // Scratch buffers, sized on demand. The DPs run over N = n+1 cells: the
  // line padded with one virtual EMPTY cell at the end, which acts as the
  // trailing gap of a block ending exactly at the last real cell, so the
  // forward DP has one uniform meaning everywhere.
  private f: Uint8Array = new Uint8Array(0);
  private g: Uint8Array = new Uint8Array(0);
  private cnt: Float64Array = new Float64Array(0);
  private prefNoFill: Int32Array = new Int32Array(0);
  private diff: Int32Array = new Int32Array(0);
  private domPad: Int8Array = new Int8Array(0);

  private ensure(n: number, k: number): void {
    const size = (n + 2) * (k + 1);
    if (this.f.length < size) {
      this.f = new Uint8Array(size);
      this.g = new Uint8Array(size);
      this.cnt = new Float64Array(size);
    }
    if (this.prefNoFill.length < n + 1) this.prefNoFill = new Int32Array(n + 1);
    if (this.diff.length < n + 2) this.diff = new Int32Array(n + 2);
    if (this.domPad.length < n + 1) this.domPad = new Int8Array(n + 1);
  }

  private pad(dom: Int8Array, n: number, k: number): Int8Array {
    this.ensure(n, k);
    this.domPad.set(dom.subarray(0, n));
    this.domPad[n] = DOM_EMPTY;
    return this.domPad;
  }

  private canEmpty(d: number): boolean {
    return (d & DOM_EMPTY) !== 0;
  }

  private canFill(d: number): boolean {
    return (d & DOM_FILLED) !== 0;
  }

  // Fill f/g boolean DPs over the padded line. Returns false when no
  // placement is consistent with the domains.
  private buildDps(dom: Int8Array, n: number, clue: number[]): boolean {
    const k = clue.length;
    const N = n + 1;
    const W = k + 1;
    const f = this.f;
    const g = this.g;
    f.fill(0, 0, (N + 1) * W);
    g.fill(0, 0, (N + 1) * W);
    // Forward: f[i][j] = first j blocks fit in cells [0, i), cell i-1 empty.
    f[0] = 1;
    for (let i = 0; i <= N; i++) {
      for (let j = 0; j <= k; j++) {
        if (!f[i * W + j]) continue;
        if (i < N && this.canEmpty(dom[i])) f[(i + 1) * W + j] = 1;
        if (j < k) {
          const b = clue[j];
          const e = i + b;
          if (e <= N) {
            let ok = true;
            for (let p = i; p < e; p++) {
              if (!this.canFill(dom[p])) { ok = false; break; }
            }
            if (ok) {
              if (e === N) f[N * W + j + 1] = 1;
              else if (this.canEmpty(dom[e])) f[(e + 1) * W + j + 1] = 1;
            }
          }
        }
      }
    }
    if (!f[N * W + k]) return false;
    // Backward: g[i][j] = blocks j..k-1 fit in real cells [i, n).
    g[N * W + k] = 1;
    for (let i = N; i >= 0; i--) {
      for (let j = k; j >= 0; j--) {
        if (i === N && j === k) continue;
        let v = 0;
        if (i < N && this.canEmpty(dom[i]) && g[(i + 1) * W + j]) v = 1;
        if (!v && j < k) {
          const b = clue[j];
          const e = i + b;
          if (e <= N) {
            let ok = true;
            for (let p = i; p < e; p++) {
              if (!this.canFill(dom[p])) { ok = false; break; }
            }
            if (ok) {
              if (e === N) {
                if (j + 1 === k) v = 1;
              } else if (this.canEmpty(dom[e]) && g[(e + 1) * W + j + 1]) {
                v = 1;
              }
            }
          }
        }
        g[i * W + j] = v;
      }
    }
    return true;
  }

  // Revise one line: possible[i] gets the mask of values cell i can still
  // take in some placement consistent with dom[]. Returns false on
  // contradiction (some cell has no possible value, or no placement).
  solve(dom: Int8Array, n: number, clue: number[], possible: Int8Array): boolean {
    const k = clue.length;
    const W = k + 1;
    const N = n + 1;
    const dp = this.pad(dom, n, k);
    if (!this.buildDps(dp, n, clue)) return false;
    const f = this.f;
    const g = this.g;
    const pref = this.prefNoFill;
    pref[0] = 0;
    for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (this.canFill(dp[i]) ? 0 : 1);
    // Possibly-filled via a difference array over valid block starts.
    const diff = this.diff;
    diff.fill(0, 0, N + 1);
    for (let j = 0; j < k; j++) {
      const b = clue[j];
      for (let s = 0; s + b <= n; s++) {
        if (!f[s * W + j]) continue;
        if (pref[s + b] - pref[s] !== 0) continue;
        const e = s + b;
        // Suffix: the gap cell e must be empty (e == n is the virtual
        // cell, always empty); the rest must fit after it.
        const suffix = (e === n ? j + 1 === k : this.canEmpty(dp[e])) && g[(e + 1) * W + j + 1] === 1;
        if (!suffix) continue;
        diff[s]++;
        diff[e]--;
      }
    }
    let run = 0;
    for (let p = 0; p < n; p++) {
      run += diff[p];
      const canF = run > 0;
      let canE = false;
      if (this.canEmpty(dp[p])) {
        for (let j = 0; j <= k; j++) {
          // f[p][j]: the first j blocks end before p. f[p+1][j]: the j-th
          // block ends exactly at p, so p itself is its trailing gap cell.
          if ((f[p * W + j] || f[(p + 1) * W + j]) && g[(p + 1) * W + j]) {
            canE = true;
            break;
          }
        }
      }
      const mask = (canF ? DOM_FILLED : 0) | (canE ? DOM_EMPTY : 0);
      if (mask === 0) return false;
      possible[p] = mask;
    }
    return true;
  }

  // Number of placements consistent with dom[], capped at cap + 1.
  countPlacements(dom: Int8Array, n: number, clue: number[], cap: number): number {
    const k = clue.length;
    const N = n + 1;
    const W = k + 1;
    const dp = this.pad(dom, n, k);
    const cnt = this.cnt;
    cnt.fill(0, 0, (N + 1) * W);
    cnt[0] = 1;
    for (let i = 0; i <= N; i++) {
      for (let j = 0; j <= k; j++) {
        const c = cnt[i * W + j];
        if (!c) continue;
        if (i < N && this.canEmpty(dp[i])) {
          const t = (i + 1) * W + j;
          cnt[t] = Math.min(cap + 1, cnt[t] + c);
        }
        if (j < k) {
          const b = clue[j];
          const e = i + b;
          if (e <= N) {
            let ok = true;
            for (let p = i; p < e; p++) {
              if (!this.canFill(dp[p])) { ok = false; break; }
            }
            if (ok) {
              const t = e === N ? N * W + j + 1 : (e + 1) * W + j + 1;
              if (e === N || this.canEmpty(dp[e])) cnt[t] = Math.min(cap + 1, cnt[t] + c);
            }
          }
        }
      }
    }
    return cnt[N * W + k];
  }

  // Enumerate every placement consistent with dom[] (caller guarantees the
  // count is small). Each placement is an Int8Array of DOM_EMPTY/DOM_FILLED.
  enumerate(dom: Int8Array, n: number, clue: number[], out: Int8Array[]): void {
    const k = clue.length;
    const cur = new Int8Array(n).fill(DOM_EMPTY);
    const rec = (j: number, pos: number): void => {
      if (j === k) {
        for (let p = pos; p < n; p++) if (!this.canEmpty(dom[p])) return;
        out.push(cur.slice());
        return;
      }
      const b = clue[j];
      let rest = 0;
      for (let t = j + 1; t < k; t++) rest += clue[t] + 1;
      const lastStart = n - b - rest;
      for (let s = pos; s <= lastStart; s++) {
        let ok = true;
        for (let p = pos; p < s; p++) if (!this.canEmpty(dom[p])) { ok = false; break; }
        if (!ok) break; // a later start only pushes the gap further right
        for (let p = s; p < s + b; p++) if (!this.canFill(dom[p])) { ok = false; break; }
        if (!ok) continue;
        if (s + b < n && !this.canEmpty(dom[s + b])) continue;
        for (let p = s; p < s + b; p++) cur[p] = DOM_FILLED;
        rec(j + 1, s + b + 1);
        for (let p = s; p < s + b; p++) cur[p] = DOM_EMPTY;
      }
    };
    rec(0, 0);
  }
}

// ---------------------------------------------------------------------------
// Whole-puzzle solver over the domain grid.
// ---------------------------------------------------------------------------
interface Budget {
  propagations: number;
}

class Solver {
  private ls = new LineSolver();
  private lineDom: Int8Array;
  private possible: Int8Array;
  private queue: number[];
  private inQueue: Uint8Array;

  private p: Puzzle;
  private budget: Budget;

  constructor(p: Puzzle, budget: Budget) {
    this.p = p;
    this.budget = budget;
    const m = Math.max(p.width, p.height);
    this.lineDom = new Int8Array(m);
    this.possible = new Int8Array(m);
    this.queue = [];
    this.inQueue = new Uint8Array(p.width + p.height);
  }

  private readLine(dom: Uint8Array, line: number, out: Int8Array): number {
    const { width, height } = this.p;
    if (line < height) {
      const base = line * width;
      for (let x = 0; x < width; x++) out[x] = dom[base + x];
      return width;
    }
    const c = line - height;
    for (let y = 0; y < height; y++) out[y] = dom[y * width + c];
    return height;
  }

  private enqueue(line: number): void {
    if (!this.inQueue[line]) {
      this.inQueue[line] = 1;
      this.queue.push(line);
    }
  }

  // Generalized arc consistency to a fixed point. Mutates dom. Returns
  // SOLVED / STUCK / CONTRADICTION.
  propagate(dom: Uint8Array): number {
    const { width, height, rows, cols } = this.p;
    const totalLines = width + height;
    this.budget.propagations++;
    this.queue.length = 0;
    this.inQueue.fill(0);
    for (let l = 0; l < totalLines; l++) this.enqueue(l);
    let head = 0;
    let open = 0; // cells whose domain is still BOTH
    for (let i = 0; i < dom.length; i++) if (dom[i] === DOM_BOTH) open++;
    while (head < this.queue.length) {
      const line = this.queue[head++];
      this.inQueue[line] = 0;
      const n = this.readLine(dom, line, this.lineDom);
      const clue = line < height ? rows[line] : cols[line - height];
      if (!this.ls.solve(this.lineDom, n, clue, this.possible)) return CONTRADICTION;
      // Intersect the possible values back into the domains.
      if (line < height) {
        const base = line * width;
        for (let x = 0; x < n; x++) {
          const cell = base + x;
          const nd = dom[cell] & this.possible[x];
          if (nd === 0) return CONTRADICTION;
          if (nd !== dom[cell]) {
            if (dom[cell] === DOM_BOTH) open--;
            dom[cell] = nd;
            this.enqueue(height + x);
          }
        }
      } else {
        const c = line - height;
        for (let y = 0; y < n; y++) {
          const cell = y * width + c;
          const nd = dom[cell] & this.possible[y];
          if (nd === 0) return CONTRADICTION;
          if (nd !== dom[cell]) {
            if (dom[cell] === DOM_BOTH) open--;
            dom[cell] = nd;
            this.enqueue(y);
          }
        }
      }
    }
    return open === 0 ? SOLVED : STUCK;
  }

  // The most constrained line with open cells: the one with the fewest
  // consistent placements. Returns null on contradiction / no open cells.
  private pickLine(dom: Uint8Array): { line: number; n: number; clue: number[]; placements: Int8Array[] | null } | null {
    const { width, height, rows, cols } = this.p;
    const totalLines = width + height;
    let bestLine = -1;
    let bestCount = BRANCH_ENUM_CAP + 1;
    let bestOpen = -1;
    for (let l = 0; l < totalLines; l++) {
      const n = this.readLine(dom, l, this.lineDom);
      let open = 0;
      for (let i = 0; i < n; i++) if (this.lineDom[i] === DOM_BOTH) open++;
      if (open === 0) continue;
      const clue = l < height ? rows[l] : cols[l - height];
      const c = this.ls.countPlacements(this.lineDom, n, clue, BRANCH_ENUM_CAP);
      if (c === 0) return null;
      if (c < bestCount || (c === bestCount && open > bestOpen)) {
        bestCount = c;
        bestLine = l;
        bestOpen = open;
        if (c === 2) break;
      }
    }
    if (bestLine < 0) return null;
    const n = this.readLine(dom, bestLine, this.lineDom);
    const clue = bestLine < height ? rows[bestLine] : cols[bestLine - height];
    let placements: Int8Array[] | null = null;
    if (bestCount <= BRANCH_ENUM_CAP) {
      placements = [];
      this.ls.enumerate(this.lineDom, n, clue, placements);
      if (placements.length === 0) return null;
    }
    return { line: bestLine, n, clue, placements };
  }

  // Pick a branch: the line with the fewest consistent placements. When a
  // line has few placements, try each (a full line fix); when it has many,
  // branch on a single open cell instead (branching factor 2), letting
  // GAC propagation do the work.
  private chooseBranch(dom: Uint8Array): number[][][] | null {
    const { width, height } = this.p;
    const pick = this.pickLine(dom);
    if (!pick) return null;
    const bestLine = pick.line;
    const n = pick.n;
    this.readLine(dom, bestLine, this.lineDom);
    if (pick.placements) {
      const branches: number[][][] = [];
      for (const pl of pick.placements) {
        const branch: number[][] = [];
        if (bestLine < height) {
          const base = bestLine * width;
          for (let x = 0; x < n; x++) {
            if (this.lineDom[x] === DOM_BOTH) branch.push([base + x, pl[x]]);
          }
        } else {
          const c = bestLine - height;
          for (let y = 0; y < n; y++) {
            if (this.lineDom[y] === DOM_BOTH) branch.push([y * width + c, pl[y]]);
          }
        }
        if (branch.length > 0) branches.push(branch);
      }
      return branches.length > 0 ? branches : null;
    }
    // Too many placements: branch on one open cell of this line.
    for (let i = 0; i < n; i++) {
      if (this.lineDom[i] !== DOM_BOTH) continue;
      const cell = bestLine < height ? bestLine * width + i : i * width + (bestLine - height);
      return [[[cell, DOM_FILLED]], [[cell, DOM_EMPTY]]];
    }
    return null;
  }

  solve(): Uint8Array | null {
    const { width, height } = this.p;
    const dom = new Uint8Array(width * height).fill(DOM_BOTH);
    interface Frame {
      dom: Uint8Array;
      branches: number[][][];
      next: number;
    }
    const stack: Frame[] = [];
    let nodes = 0; // per-puzzle node count; the propagation budget is global
    const backtrack = (): boolean => {
      while (stack.length > 0) {
        const fr = stack[stack.length - 1];
        if (fr.next < fr.branches.length) {
          const br = fr.branches[fr.next++];
          dom.set(fr.dom);
          for (const [cell, v] of br) dom[cell] = v;
          return true;
        }
        stack.pop();
      }
      return false;
    };
    for (;;) {
      if (nodes >= MAX_NODES_PER_PUZZLE) return null;
      if (this.budget.propagations >= MAX_PROPAGATIONS_TOTAL) return null;
      nodes++;
      const st = this.propagate(dom);
      if (st === SOLVED) return dom;
      if (st === CONTRADICTION) {
        if (!backtrack()) return null;
        continue;
      }
      // STUCK: branch on the most constrained line.
      const branches = this.chooseBranch(dom);
      if (!branches) return null;
      if (branches.length === 1) {
        // A line with a single placement: forced, apply it and propagate
        // again without pushing a choice frame.
        for (const [cell, v] of branches[0]) dom[cell] = v;
        continue;
      }
      stack.push({ dom: dom.slice(), branches, next: 1 });
      for (const [cell, v] of branches[0]) dom[cell] = v;
    }
  }
}

function solvePuzzle(p: Puzzle, budget: Budget): Int8Array {
  const solver = new Solver(p, budget);
  const solved = solver.solve();
  const grid = new Int8Array(p.width * p.height);
  if (solved) {
    for (let i = 0; i < grid.length; i++) grid[i] = solved[i] === DOM_FILLED ? 2 : 1;
    return grid;
  }
  // Fallback: a well-formed grid (all empty) so the instance stays
  // answered in format even when the search budget ran out.
  return grid;
}

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const budget: Budget = { propagations: 0 };
  for (const id of readdirSync(inputDir).sort()) {
    const text = readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8');
    const p = parsePuzzle(text);
    const grid = solvePuzzle(p, budget);
    const lines: string[] = [];
    for (let y = 0; y < p.height; y++) {
      let row = '';
      for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === 2 ? '#' : '.';
      lines.push(row);
    }
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), lines.join('\n') + '\n');
  }
}

main();
