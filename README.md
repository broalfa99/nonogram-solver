[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/broalfa99/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/broalfa99/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

A fast, deterministic nonogram (paint-by-numbers) solver in a single
`main.ts`, written for the make.fun bounty
[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202).

`node /bot/main.ts` reads the ten puzzles under `/input/<id>/puzzle.txt` and
writes each answer to `/output/<id>/solution.txt` — one `#`/`.` grid per
puzzle — inside a single 60-second wall budget for the whole set.

## How it solves

1. **Exact line solving** by dynamic programming: for every line, a
   prefix/suffix DP over block placements (plus boundary-aware tables) works
   out for each cell whether it can be filled and whether it can be empty in
   some completion, and fixes the forced cells. Rows and columns propagate
   to a fixed point through a dirty-line queue.
2. **Full-line probing**: each unknown cell of the most constrained line is
   tried both ways with propagation; a contradiction proves the other value.
3. **Line-placement backtracking**: the search branches on a whole line at
   once, trying each of its valid placements (the line with the fewest
   placements wins), with propagation at every node — falling back to
   single-cell branching when a line has too many placements to enumerate.

Everything is deterministic: the search is budgeted in work (line solves
performed), never in wall-clock time, so two runs of the program write
byte-identical answers. No clock is read, no randomness is used, no network
is touched.

## Local score (practice set)

| | solved | score |
|---|---|---|
| This solver | 5 / 10 | 500,000 |
| House baseline (line-guess 1.0.0) | 2 / 10 | 200,000 |

The whole practice set runs in ~19 s on one CPU, well inside the 60 s wall.

## License

MIT — see [LICENSE](LICENSE).
