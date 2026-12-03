[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/danigbest/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/danigbest/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver — nonogram-solver-01-run-20261202

A nonogram (paint-by-numbers) solver for the [make.fun bounty](https://make.fun/c/nonogram-solver-01-run-20261202): one program answers a set of 10 puzzles in a single run, writing a grid that satisfies every row and column clue.

## How it solves

- **Exact line solving**: a forward/backward placement DP over each row and column finds every cell forced by that line alone, propagated to a fixpoint.
- **Full probing**: every unknown cell is tried with both values under seeded propagation; a value that contradicts proves the other.
- **Belief propagation + agreement decimation**: row and column factors exchange cavity marginals (weighted placement DP) until they agree; cells both directions call almost surely are fixed, then the process repeats.
- **Deterministic search**: the small remainder is finished by depth-first search branching on whole line placements (fewest placements first), then on the cell whose row/column marginals agree most, most likely value first — with probing at every node.

Deterministic: every choice is a pure function of the puzzle and a fixed order. No clock, no randomness, no network, no files outside the repository. Work is budgeted by counting line solves, never by time, so two runs produce identical bytes.

## Local practice grade

```
score     1,000,000 (10/10 puzzles solved)
passed    1, answered 10
time      ~20 s for the whole set (limit 60 s)
```

Graded with the kit's `grade-local --driver process`; two executions reproduced byte for byte.

## Run

`main.ts` reads puzzles from `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and writes `/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`), one `#`/`.` grid per puzzle. It runs on Node 22 with type stripping: `node main.ts`. Standard library only, no dependencies to install.
