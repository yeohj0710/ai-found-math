# Lean proof of the upper bound for Re-Pair

Lean 4.37.1, Mathlib v4.37.1.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the theorems and their axioms (propext, Classical.choice, Quot.sound).

| Statement | Name | File |
|---|---|---|
| the ratio bound | `RP.re_pair_ratio` | Main.lean |
| every word has a run that stops | `RP.re_pair_stops` | Main.lean |
| the scan finds a largest set of disjoint matches | `RP.cnt_max'` | Scan.lean |
| Proposition 6 of the paper for one word of weight one, the disjoint count and epsilon = 1/M with a whole number M >= 2, with explicit constants | `RP.prop6` | Phases.lean |

`re_pair_ratio` says: let `s` be a nonempty word of length `n` over any type of letters, and let `g` be any straight-line grammar for `s`. If Re-Pair, started on `s`, has made `t` new symbols and the remaining row `T` has no pair with two disjoint matches, then

`2 t + |T| <= 8001 * size g * n^(2/5) * (1 + floor(log2 n))^(4/5)`.

The left side is the size of the grammar that Re-Pair writes: two for each new symbol, and the start rule. Ties are arbitrary. This is the polynomial bound in Theorem 1 of the paper on common cuts, for a most frequent pair by disjoint matches.

To judge the statement, read these definitions.

- `rep x y z` (Scan.lean): replaces the pair `x y` by `z` in one scan from the left. `cnt x y` counts its replacements.
- `RePair s t T` (Algorithm.lean): after `t` steps the word `s` has become the row `T`. Each step takes a pair with the largest count. Step `t` makes the symbol `Sum.inr t`, so the symbol is new. The definition allows steps with count one. A run that stops earlier is also a run in this sense, so the theorem holds for it.
- `Grammar`, `Grammar.size`, `Grammar.exp` (Main.lean): a rule for every variable, a rank that decreases along the rules, the total length of the rules and the word of a variable.

Not covered: counting with overlaps, the rule that replaces a most frequent substring (Section 11), the bound for small grammars in the second formula of Theorem 1, and Theorem 2 on weighted lists of words. The other two papers of this study are not covered either. The constant 8001 is far from the best possible.

The proof follows the paper. The differences are small. Only one word of weight one is treated, so the phases with very low scores are not needed. A step may be special without ending a phase. The word is a function on positions, and a state of the algorithm is the set of cuts between tokens that survive.

The modules were first compiled one by one against an existing Mathlib build of the same version. Later `lake build` was run to the end on a copy of these files, with the Mathlib packages already on the machine. A fresh download of Mathlib was not tested.

The Lean proof was written by Claude Opus 5.6. No human expert has reviewed it. The files are free to use with attribution (MIT license).
