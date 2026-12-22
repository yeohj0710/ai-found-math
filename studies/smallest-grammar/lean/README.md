# Lean 4 proof: a sublogarithmic approximation for the smallest grammar

This project proves the size bounds of *A sublogarithmic approximation for the smallest grammar* in Lean 4.37.1 with Mathlib v4.37.1.

**What is proved.** Write `g` for the size of a smallest grammar of a nonempty string `T` of length `n`, `γ` for the size of its smallest string attractor, `δ` for its substring complexity, and `ℓ(x) = 1 + ln(n/x)`.

- `main_poly` (Theorem 1.1 with polynomial instead of linear time): there is one fixed program that turns every nonempty string `T` of natural numbers into a grammar `G` that generates exactly `T`, with
  - `|G| ≤ C · g ℓ(g) / ln(2 + ℓ(g))`,
  - `|G| ≤ C · γ ℓ(γ) / ln(2 + γ/δ)`,
  - `|G| ≤ C · δ ℓ(δ)² / ln(2 + ℓ(δ))`.

  The program is written in the WHILE language of N. D. Jones. Its number of steps is at most a polynomial in the length of `T` plus the sum of its letters.
- `joint_upper` (Theorem 1.2, upper bounds): there is one constant `C` such that for every string over every alphabet, `g ≤ C · γ ℓ(γ) / ln(2 + γ/δ)` and `g ≤ C · δ ℓ(δ)² / ln(2 + ℓ(δ))`.
- `tight` (Theorem 1.2, lower bound): the first bound is best possible up to a constant. For all integers `r, d ≥ 1` and `n ≥ d · 4^(r+2)` there is a string of length `n` with `δ = Θ(d)`, `γ = Θ(d r)` and `g ≥ c · γ ℓ(γ) / ln(2 + γ/δ)`.

| Name | File | Meaning |
|---|---|---|
| `MainPoly`, `JointUpper`, `Tight` | `Grammar/Statement.lean` | the statements |
| `Grammar.main_poly` | `Grammar/Main.lean` | the approximation algorithm, polynomial time |
| `Grammar.joint_upper` | `Grammar/Joint.lean` | the two upper bounds |
| `Grammar.tight` | `Grammar/Lower.lean` | the lower bound |

**What is not proved here.** The linear running time of Theorem 1.1 and the version for compressed input are not formalized. The program in this project is a simpler polynomial-time algorithm built on the ideas of the paper, not the linear-time algorithm of the paper. The constants and the degree of the polynomial are very large and not optimized. The program is meant for the proof, not for practical use.

**What a reader still has to check.** Lean checks that the proofs are correct. It cannot check that the definitions in `Grammar/Statement.lean` say what the paper says. That file is short and uses only Mathlib. Please read it.

**Differences from the paper.** For Theorem 1.2, the orders of the blocks are chosen one step at a time, each at least as good as the average; only the cover for `δ ℓ(δ)` is used; the lower bound treats all copies at once. For Theorem 1.1, the orders come from two colours chosen greedily, every rule is a factorization into the fewest available strings, and the program tries all values of the parameter `b` and keeps the smallest grammar.

## Check it yourself

Install [elan](https://github.com/leanprover/elan), then run in this folder:

    lake exe cache get
    lake build --log-level=error
    lake env lean Ax.lean

If the build runs out of memory, set the environment variable `LEAN_NUM_THREADS=3`.

The last command prints the statements and the axioms. Only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean, may appear.

`audit.sh` runs the build, the axiom check and an independent replay of all proofs with `leanchecker`. The lakefile turns warnings off because Lake 4.37.1 repeats them along the import chain and runs out of stack in this project.

The files are free to use with attribution (MIT license). No human expert has reviewed them.

The Lean proof was written by AI systems, almost entirely by Claude Opus 5.6. GPT-6.3 Astra wrote the file `Grammar/Measures.lean`.
