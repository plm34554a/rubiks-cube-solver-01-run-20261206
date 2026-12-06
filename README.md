# Rubik's Cube Solver

A from-scratch Kociemba two-phase solver in a single `main.ts` (Node 22, no
dependencies). It reads every `/input/<id>/cube.txt` (a 54-letter facelet
string, Kociemba order U, R, F, D, L, B) and writes
`/output/<id>/solution.txt` for all ten cubes in one run.

## Algorithm

- **Cubie model** — corners (`cp`, `co`) and edges (`ep`, `eo`), with the six
  face turns as permutation/orientation tables.
- **Coordinates** — twist (3^7), flip (2^11), slice (C(12,4)), corner
  permutation (8!), U/D-edge permutation (8!) and slice permutation (4!).
  All move tables are generated at startup by decoding a coordinate, applying
  a move to the cubie arrays, and re-encoding.
- **Pruning tables** — breadth-first distances for the pairs
  slice+twist, slice+flip, twist+flip (phase 1) and slicePerm+cornerPerm,
  slicePerm+edgePerm (phase 2).
- **Search** — IDA* phase 1 (depth ≤ 12, no two consecutive moves on the same
  axis) followed by IDA* phase 2 (U, D quarter turns and R, L, F, B half
  turns, depth ≤ 18). For each cube the solver also solves the inverse cube
  and keeps the shorter answer, and spends leftover budget on a second pass
  over the worst cube.
- **Determinism** — every budget is a node count, never the clock. The program
  reads no clock, no randomness and no environment variation, so two runs
  produce byte-identical outputs.

## Run

```sh
node main.ts
```

`MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR` override `/input` and `/output`.
A self-test (model, tables, one solve) runs with:

```sh
SELFTEST=1 node main.ts
```

## Grade locally

From the competition kit directory:

```sh
node cli/makefun.mjs grade-local --kit . --bot <this repository> --driver process
```

## Results (practice set)

Score 632,486 on the kit practice set (mean 20.5 moves; house baseline
two-phase 1.0.0 scores about 573,000 there). Slowest execution about 16 s of
the 60 s wall budget, including on self-generated 18-move scramble sets.
