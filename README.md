# Nonogram Solver — make.fun bounty entry

A nonogram (paint-by-numbers) solver written from scratch in TypeScript for
Node 22, with no dependencies. Built for the make.fun bounty
[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202).

## What it does

One run answers a whole set of 10 puzzles: it reads
`/input/i001` … `/input/i010/puzzle.txt` and writes
`/output/<id>/solution.txt` for each (`#` filled, `.` empty, one line per
row).

## How it works

- **Exact line solving** — forward/backward dynamic programming over block
  placements finds every cell forced by a row or column clue on its own.
- **Constraint propagation** — solved lines re-trigger the lines crossing
  them until a fixed point is reached.
- **Placement counting** — a counting DP gives the number of placements of
  every line and each cell's fill/empty split, used to pick the most
  constrained line and the most balanced branching cell.
- **Probing** — on the most constrained line, every placement is tried with
  full propagation; contradicting placements are dropped and cells all
  survivors agree on are fixed. Unknown cells are probed both ways the
  same way.
- **Backtracking search** — depth-first search over whole line placements
  (or single cells when a line has too many placements), with a
  work-based node budget shared across the set.

The search budget is counted in work (search nodes), never in wall-clock
time, and the branching order is fixed — so two executions write
byte-identical output. The whole set runs in about 9 seconds on one CPU.

## Run it

```sh
node main.ts            # reads /input, writes /output
node main.ts <in> <out> # custom input/output directories (for testing)
```

## Practice score

500,000 / 1,000,000 on the kit's practice set (5 of 10 instances solved;
the house baseline line-guess 1.0.0 scores 200,000 there).

## License

MIT — see [LICENSE](LICENSE).
