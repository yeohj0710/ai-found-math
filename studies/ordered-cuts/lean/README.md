# Lean proof of the three flow-cut gaps

Lean 4.37.1, Mathlib v4.37.1.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the theorems and their axioms (propext, Classical.choice, Quot.sound).

Write `LP` for the least cost of feasible lengths (`LPval`) and `OPT` for the least cost of a cut (`OPTval`). Costs are nonnegative reals, the graph has finitely many edges and the terminals are distinct. The main statements are in Gaps.lean.

| Problem | Every instance | Some instance with positive costs and `LP > 0` |
|---|---|---|
| Directed linear cut | `linear_up`: `OPT <= 64 log log k * LP` for `k >= 21` | `linear_low`: `OPT >= (log log k / 36) * LP` for large `k` |
| Directed skew multicut | `skew_up`: the same | `skew_low`: the same |
| Undirected skew multicut | `uskew_up`: `OPT <= 1200 * 2^(log* k) * LP` | `uskew_low`: `OPT >= 2^(log* k) / 64 * LP` for `k > 65536` |

Large `k` means `k >= max 21 (KK 1)` with `KK 1 = 2 * 2^8192`. The iterated logarithm `lst k` is the least `h` with `k <= TT h`, where `TT 0 = 1` and `TT (h+1) = 2 ^ TT h`. Linear cut has `k` terminals, skew multicut has `k` pairs.

To judge the statements, read Defs.lean: `Walk`, `Reach`, `Feasible`, `IsCut`, `SkewFeasible`, `IsSkewCut`, the undirected versions `UWalk`, `UReach`, `USkewFeasible`, `IsUSkewCut`, and `TT`, `lst`, `LPval`, `OPTval`.

This is Theorem 1 of the paper without its additions. Not covered: layered acyclic or unit-cost examples, the running time of the rounding, the hardness of approximation, the communication networks and the bound on the length of a directed cycle. The equality of the linear program with the maximum flow is the usual duality and is not proved here either. The constants differ from those in the paper. The lower bounds exceed 1 only for extremely large `k` (`log log k > 36`, or `log* k > 6`). Two steps are organised differently: random numbers are replaced by one choice per step that is good on average, and the random windows are counted instead of sampled.

The modules were first compiled one by one against an existing Mathlib build of the same version. Later `lake build` was run to the end on a copy of these files, with the Mathlib packages already on the machine. A fresh download of Mathlib was not tested.
