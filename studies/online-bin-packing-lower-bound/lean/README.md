# Lean proof of the lower bound 1.5427845 for online bin packing

Lean 4.37.1, Mathlib v4.37.1.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the theorems and their axioms (propext, Classical.choice, Quot.sound).

- `OnlineBinPacking.online_lower_bound` (LowerBound.lean). For every deterministic online algorithm that never overfills a bin and every constant `K` there is a finite input with sizes in `(0, 1]` on which the algorithm uses more than `1.5427845 * OPT + K` bins.
- `OnlineBinPacking.ratio_ge`. If `cost <= r * OPT + K` holds for all inputs, then `r >= 1.5427845`.
- `OPT_spec` and `valid_exists` test the definitions: the minimum in `OPT` is attained, and algorithms that never overfill a bin exist.

To judge the statements, read Defs.lean: `Alg`, `place`, `run`, `load`, `cost`, `Sizes`, `Valid`, `Fits`, `OPT`.
An algorithm is a function from the list of sizes seen so far, ending with the current item, to the name of a bin. Its own earlier choices are determined by that list, so this covers all deterministic algorithms. It is not told how many items will come.

This is the case of depth two in the paper (15 possible stops). The value 1.542784537... for all depths, and randomized algorithms, are not covered. The value 1.5427845 is slightly below the exact root for depth two, 1.54278452046... The best earlier bound we know, by Balogh, Bekesi, Dosa, Epstein and Levin, is about 1.542780906.

The modules were first compiled one by one against an existing Mathlib build of the same version. Later `lake build` was run to the end on a copy of these files, with the Mathlib packages already on the machine. A fresh download of Mathlib was not tested.
