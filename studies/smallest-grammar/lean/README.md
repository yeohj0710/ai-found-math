# Lean 4 proof of the joint bounds for the smallest grammar

This project proves the bounds of Theorem 1.2 of *A sublogarithmic approximation for the smallest grammar*, for the smallest grammar, in Lean 4.37.1 with Mathlib v4.37.1.

**What is proved.** Write `g` for the size of a smallest grammar of a nonempty string `T` of length `n`, `γ` for the size of its smallest string attractor, `δ` for its substring complexity, and `ℓ(x) = 1 + ln(n/x)`.

- `joint_upper`: there is one constant `C` such that for every string over every alphabet, `g ≤ C · γ ℓ(γ) / ln(2 + γ/δ)` and `g ≤ C · δ ℓ(δ)² / ln(2 + ℓ(δ))`.
- `tight`: the first bound is best possible up to a constant. For all integers `r, d ≥ 1` and `n ≥ d · 4^(r+2)` there is a string of length `n` with `δ = Θ(d)`, `γ = Θ(d r)` and `g ≥ c · γ ℓ(γ) / ln(2 + γ/δ)`.

| Name | File | Meaning |
|---|---|---|
| `JointUpper`, `Tight` | `Grammar/Statement.lean` | the statements |
| `Grammar.joint_upper` | `Grammar/Joint.lean` | the two upper bounds |
| `Grammar.tight` | `Grammar/Lower.lean` | the lower bound |

**What is not proved here.** Theorem 1.1, the approximation algorithm, is not formalized: neither its ratio in terms of `g`, nor its running time, nor the version for compressed input. `Grammar/Statement.lean` also contains the definition `MainPoly`, a polynomial-time form of Theorem 1.1. It is a statement only. Nothing in this project proves it. The upper bounds say that a small grammar exists. The paper states them for the grammar that its algorithm builds, and that part is not formalized either. The constants are very large and not optimized.

**What a reader still has to check.** Lean checks that the proofs are correct. It cannot check that the definitions in `Grammar/Statement.lean` say what the paper says. That file is short and uses only Mathlib. Please read it.

**Differences from the paper.** The proof follows the paper, with some simplifications. The orders of the blocks are chosen one step at a time, each at least as good as the average. Only the cover for `δ ℓ(δ)` is used, and all needed parts of listed strings are written at once instead of by a dictionary. The lower bound treats all copies at once instead of projecting the grammar to each copy.

## Check it yourself

Install [elan](https://github.com/leanprover/elan), then run in this folder:

    lake exe cache get
    lake build --log-level=error
    lake env lean Ax.lean

If the build runs out of memory, set the environment variable `LEAN_NUM_THREADS=3`.

The last command prints the statements and the axioms. Only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean, may appear.

The Lean proof was written by AI systems, almost entirely by Claude Opus 5.6. GPT-6.3 Astra wrote the file `Grammar/Measures.lean`.
