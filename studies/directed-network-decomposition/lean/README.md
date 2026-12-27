# Lean 4 proof: directed network decomposition and the girth of digraphs

Lean 4.37.1 and Mathlib v4.37.1. In this folder:

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the four statements and the axioms they use (propext, Classical.choice, Quot.sound). The modules build in about five minutes after Mathlib is there.

| Statement | Name | File |
|---|---|---|
| colouring theorem | `Decomp.netdecomp` | Rounds.lean |
| it is sharp up to the constant | `Decomp.netdecomp_sharp` | Main.lean |
| upper bound for the girth | `Decomp.girth_upper` | Main.lean |
| lower bound for the girth | `Decomp.girth_lower` | Main.lean |

To judge the statements you need only the definitions `Walk` (Walks.lean), `Reach` (Rounds.lean), `IsCycle` and `Colourable` (Main.lean).

The vertex set is a finite `V : Type`. This is no loss, because every finite set is in bijection with one of these. `G : V → V → Prop` is any relation, so loops and pairs of opposite arcs are allowed. The first theorem gives the bound for `(u, v)`, and by symmetry for `(v, u)`.

What a reader still has to check: Lean checks the proofs, not whether these definitions say what the paper says.

Optional: a second kernel. `leanexport DirectedDecomposition.Main -- Decomp.netdecomp Decomp.netdecomp_sharp Decomp.girth_upper Decomp.girth_lower` writes about 100 MB, which `nanoda_bin` checked without errors.

The `lake` commands were not run on the machine that made the proof. There the modules were compiled one by one with `lean` against an existing Mathlib build of the same version.

The Lean proof was written by Claude Opus 5.6. No human expert has reviewed it. The files are free to use with attribution (MIT license).
