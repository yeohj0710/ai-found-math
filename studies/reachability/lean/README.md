# Lean 4 proof of the size bound

This project proves Theorem 4.12 of *Representing strings in space proportional to their smallest attractor* in Lean 4.37.1 with Mathlib v4.37.1.

**What is proved.** There is one constant `C` such that for every `n ≥ 1` there is an injective code from the strings of length `n` over an alphabet of `n` letters to bit strings, and the code of `T` has at most `C · (∑ μ) · log₂(n+2)` bits for every fractional attractor `μ` of `T`. For a string attractor `Γ` this gives `C · |Γ| · log₂(n+2)` bits.

| Name | File | Meaning |
|---|---|---|
| `SizeBound` | `Attractor/Statement.lean` | the statement |
| `Attractor.sizeBound` | `Attractor/Final.lean` | the theorem |
| `Attractor.reachable` | `Attractor/Final.lean` | the corollary for string attractors |

**What is not proved here.** The code is only shown to exist, separately for each `n`. The deterministic algorithms and their running time (Section 5, part of Theorem 1.1) and the count of strings with a given `γ` (Theorem 1.2, Section 6) are not formalized. The constant is not optimized.

**What a reader still has to check.** Lean checks that the proof is correct. It cannot check that the definitions in `Attractor/Statement.lean` say what the paper says. That file is short and uses only Mathlib. Please read it.

## Check it yourself

Install [elan](https://github.com/leanprover/elan), then run in this folder:

    lake exe cache get
    lake build --log-level=error
    lake env lean Ax.lean

Keep `--log-level=error`: without it Lake repeats one harmless warning so often that the log grows to several gigabytes. The build needs about 10 GB of free memory. If it runs out, set the environment variable `LEAN_NUM_THREADS=3`.

The last command prints the definitions and the axioms. Only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean, may appear.

The Lean proof was written by AI systems (GPT-6.3 Astra and Claude Opus 5.6).
