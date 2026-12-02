# Nonogram Solver

[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/imusic-487/nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/imusic-487/nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A deterministic nonogram solver for the make.fun bounty
[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202).
Node 22 runs `node /bot/main.ts`; JavaScript/TypeScript only, Node built-ins
only, nothing installed.

## How it works

`main.ts` is a self-contained solver (no dependencies):

- **Line solver** — an exact dynamic program over per-cell domains. For
  each row/column it computes, for every cell, which values (empty/filled)
  appear in *some* placement consistent with the clue and the current
  domains. The DP runs over the line padded with one virtual empty cell,
  which makes the "block ends exactly at the last cell" case uniform.
- **Generalized arc consistency (GAC)** — domains are bitmasks
  (`1` empty possible, `2` filled possible, `3` both). A queue-based
  fixed point intersects each line's possible values back into the cell
  domains until nothing changes or a contradiction appears.
- **Depth-first search** — when propagation stalls, the solver branches on
  the most constrained line (fewest consistent placements). Lines with few
  placements are tried placement by placement; a line with very many
  placements falls back to branching on a single open cell, so a huge
  placement count cannot blow up the tree.
- **Deterministic budgets** — the search is bounded by work counts only
  (nodes per puzzle, total propagations), never by the wall clock, so two
  runs write identical bytes. Every instance is always answered in format
  (an all-empty grid is written if a search budget runs out).

## Layout

- `main.ts` — the solver (repo root, as required).
- `README.md` — this file.
- `LICENSE` — MIT.
- `.makefun/owner.json` — owner claim for the make.fun entry.

## Local test

The kit's local grader (from the competition kit):

```sh
node cli/makefun.mjs grade-local --kit <kit-dir> --bot <repo-dir> --driver process
```

Practice-set result (kit practice instance, drand round 34439915):
**400,000 / 1,000,000** — instances i001–i004 solved (1000 points each),
i005–i010 unanswered within the deterministic search budget. Two
executions: 33.2 s and 32.4 s of the 60 s wall budget, byte-identical
outputs (deterministic).

## License

MIT — see `LICENSE`.
