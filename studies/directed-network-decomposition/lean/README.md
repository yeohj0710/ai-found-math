# Lean 4 proof: directed network decomposition and the girth of digraphs

Lean 4.37.1 and Mathlib v4.37.1. In this folder:

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the statements and the axioms they use (propext, Classical.choice, Quot.sound). The modules build in about five minutes after Mathlib is there.

| Statement | Name | File |
|---|---|---|
| colouring theorem | `Decomp.netdecomp` | Rounds.lean |
| it is sharp up to the constant | `Decomp.netdecomp_sharp` | Main.lean |
| upper bound for the girth | `Decomp.girth_upper` | Main.lean |
| lower bound for the girth | `Decomp.girth_lower` | Main.lean |
| undirected graphs, a variant of the argument in Section 1 | `Decomp.undirected`, `Decomp.undirected_local` | Undirected.lean |

To judge the statements you need only the definitions `Walk` (Walks.lean), `Reach` (Rounds.lean), `IsCycle` and `Colourable` (Main.lean).

The vertex set is a finite `V : Type`. This is no loss, because every finite set is in bijection with one of these. `G : V → V → Prop` is any relation, so loops and pairs of opposite arcs are allowed. The first theorem gives the bound for `(u, v)`, and by symmetry for `(v, u)`.

`Decomp.undirected` was added later. It says: the vertices of an undirected graph on `N` vertices can be coloured with `k` colours so that two vertices in one component of a colour class are at distance at most `2k(N^(1/k) + 1)` in the whole graph. This is not new. It is close to results of Linial and Saks and of Papasoglu. The paper is older than this file and says that the undirected part is not in Lean.

What a reader still has to check: Lean checks the proofs, not whether these definitions say what the paper says.

Optional: a second kernel. `leanexport DirectedDecomposition.Main -- Decomp.netdecomp Decomp.netdecomp_sharp Decomp.girth_upper Decomp.girth_lower` writes about 100 MB, which `nanoda_bin` checked without errors. Undirected.lean was checked the same way in a separate run.

The modules were first compiled one by one against an existing Mathlib build of the same version. Later `lake build` was run to the end on a copy of these files, with the Mathlib packages already on the machine. A fresh download of Mathlib was not tested.

The Lean proof was written by Claude Opus 5.6. No human expert has reviewed it. The files are free to use with attribution (MIT license).
