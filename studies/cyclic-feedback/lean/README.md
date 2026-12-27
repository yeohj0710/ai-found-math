# Lean proof of the order of the smallest digraph

Lean 4.37.1, Mathlib v4.37.1.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the theorems and their axioms (propext, Classical.choice, Quot.sound).

Let `minOrder g` be the least number of vertices of a digraph of girth at least `g` in which some least feedback vertex set contains a directed cycle. The main statement is in Main.lean.

- `minOrder_theta`: `g^2 / log log g / 800 <= minOrder g <= 2720 * g^2 / log log g` for every `g >= 2^90123`.
- `order_low`: the lower bound for every single digraph and every `g >= 21`.
- `girth_upper'` and `girth_lower` (Size.lean): the same in terms of the number `n` of vertices. The girth is at most `20 * sqrt(n log log n)` for `n >= 21`, and for all large `n` some digraph on exactly `n` vertices has girth at least `sqrt(n log log n / 4000)`.
- `girthGe_iff`: `GirthGe` is defined with closed walks. This lemma says that it is the same as "every directed cycle without a repeated vertex has at least `g` arcs".

To judge the statements, read Digraph.lean: `Step`, `GirthGe`, `On`, `Acyc`, `FVS`, `MinFVS`, `Good`, `minOrder`. A digraph is any relation on a finite type. Loops are allowed there and count as cycles of length one, so girth at least two excludes them.

This is Theorem 1 of the paper without its additions. Not covered: that the example can be made strongly connected with girth exactly `g`, with a unique shortest cycle and a unique least feedback vertex set, and with a feedback vertex set that contains no cycle. Also not covered: that the order stays the same if *every* least feedback vertex set must contain a cycle, and the corollary on digraphs that need more than two acyclic colours. Theorems 2 and 3 are not covered either. The constants differ from those in the paper, and the bound `2^90123` is far from the best possible.

The construction is the one in the paper with small changes: all blocks have the same length, the least number of vertices is proved but not that the least set is unique, and the random windows are counted instead of sampled. The modules Network to Skew are the same as in the Lean proof of the study on ordered cuts in this repository, apart from names.

The modules were first compiled one by one against an existing Mathlib build of the same version. Later `lake build` was run to the end on a copy of these files, with the Mathlib packages already on the machine. A fresh download of Mathlib was not tested.

The Lean proof was written by Claude Opus 5.6. No human expert has reviewed it. The files are free to use with attribution (MIT license).
