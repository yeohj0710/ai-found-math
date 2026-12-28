# Lean proofs of upper bounds for Re-Pair

Lean 4.37.1, Mathlib v4.37.1.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the theorems and their axioms (propext, Classical.choice, Quot.sound).

| Statement | Name | File |
|---|---|---|
| the bound with exponent 1/3 (Theorem 1 of paper 4) | `RP.re_pair_third` | Third.lean |
| the bounds for every power k (Theorem 2 of paper 4) | `RP.re_pair_all` | AllPowers.lean |
| the main inequality (Proposition 3 of paper 4) | `RP.prop3` | Inequality.lean |
| the bounds for every power k when overlapping occurrences count (Theorem 3 of paper 4) | `RP.Ov.re_pair_overlap` | Overlap/Main.lean |
| the same bounds for the rule that replaces a most frequent substring (Theorem 4 of paper 4) | `RP.block_third`, `RP.block_all` | Substring.lean |
| the bounds for every power k for byte-pair encoding on a list of words (Theorem 5 of paper 4) | `RP.Li.bpe_counts`, `RP.Li.bpe_bound` | Lists/Counts.lean, Lists/Main.lean |
| every grammar has an equivalent one of size at most 12 times as large and of depth O(log^2 n) (Theorem 6 of paper 4) | `RP.Bal.balance` | Depth/Balance.lean |
| exponent 1/3 for any grammar, with no cited theorem (Section 10 of paper 4) | `RP.Bal.re_pair_third` | Depth/Main.lean |
| the bounds for every power k for any grammar: disjoint count, count with overlaps, substrings, lists of words | `RP.Bal.re_pair_all`, `RP.Bal.re_pair_overlap`, `RP.Bal.block_all`, `RP.Bal.bpe_counts` | Depth/Main.lean, Depth/Lists.lean |
| the bounds for every power k with one explicit constant, and the best power in closed form, for small grammars (Theorem 7 of paper 4, disjoint count) | `RP.re_pair_uniform`, `RP.re_pair_exp`, and `RP.Bal.re_pair_exp` for any grammar | Small/Rounds.lean, Small/Closed.lean, Small/Main.lean |
| the ratio bound with exponent 2/5 (paper 1) | `RP.re_pair_ratio` | Main.lean |
| every word has a run that stops | `RP.re_pair_stops`, `RP.Ov.re_pair_stops` | Main.lean, Overlap/Main.lean |
| the scan finds a largest set of disjoint matches | `RP.cnt_max'` | Scan.lean |
| Proposition 6 of paper 1 for one word of weight one, the disjoint count and epsilon = 1/M with a whole number M >= 2, with explicit constants | `RP.prop6` | Phases.lean |

`re_pair_ratio` says: let `s` be a nonempty word of length `n` over any type of letters, and let `g` be any straight-line grammar for `s`. If Re-Pair, started on `s`, has made `t` new symbols and the remaining row `T` has no pair with two disjoint matches, then

`2 t + |T| <= 8001 * size g * n^(2/5) * (1 + floor(log2 n))^(4/5)`.

The left side is the size of the grammar that Re-Pair writes: two for each new symbol, and the start rule. Ties are arbitrary. This is the polynomial bound in Theorem 1 of the paper on common cuts, for a most frequent pair by disjoint matches.

`re_pair_third` has the same hypotheses and one more: every rank `g.rk v` is less than `h`. The conclusion is

`2 t + |T| <= 416201 * size g * n^(1/3) * (floor(log2 n) + 6)^(7/3) * h^(2/3)`.

The rank can be any number that falls along the rules, so `h` can be the depth of the grammar. With a grammar of logarithmic depth the ratio is O(n^(1/3) log^3 n). That every grammar has an equivalent one of size O(g) and depth O(log n) is a theorem of Ganardi, Jez and Lohrey (Journal of the ACM, 2021). It is not proved here. The folder Depth proves a weaker form, with depth O(log^2 n). With it `Bal.re_pair_third` says for any grammar `g` for `s`:

`2 t + |T| <= 13000000 * size g * n^(1/3) * (floor(log2 n) + 6)^(11/3)`.

The other theorems of the namespace `Bal` are the bounds for every `k` with `(floor(log2 n) + 6)^(2k)` in place of `h^k`.

`re_pair_all` says: for every `k` there is a constant `C`, the same for all words, grammars and runs, with

`(2 t + |T|)^(k+1) <= C * n * (size g)^(k(k+1)/2) * (floor(log2 n) + 6)^(k(k+5)/2) * h^k`.

`Ov.re_pair_overlap` says the same for the relation `Ov.RePair`, where all occurrences of a pair count, overlapping ones too. The power of the logarithm is `k(k+3)` in place of `k(k+5)/2`:

`(2 t + |T|)^(k+1) <= C * n * (size g)^(k(k+1)/2) * (floor(log2 n) + 6)^(k(k+3)) * h^k`.

The replacement is the same scan from the left, and the run stops when no pair has two disjoint matches. For `k = 2` and a grammar of logarithmic depth the ratio is O(n^(1/3) log^4 n).

`block_third` and `block_all` are the bounds of `re_pair_third` and `re_pair_all` for the relation `Block`. There each step replaces a block of at least two letters that has the largest number of disjoint matches among all such blocks. The size is `m + |T|`, where `m` is the total length of the rules made. The run stops when no block has two disjoint matches, and `block_stops` shows that every word has such a run. The matches are counted in the word that is left, not in the rules. This is no loss, because a pair inside a finished rule has only one disjoint occurrence in the whole grammar. That remark is proved in paper 1 and not in Lean.

`Li.bpe_bound` is about a list `S` of nonempty words in which words may repeat, so a word with count `a` is listed `a` times. Let `g` be a grammar with a variable for each word of the list and with all ranks less than `h`, let `N` be the total number of letters in `S`, and let `excess` be the number of tokens beyond one per word. After `t` merges, with rows of tokens `T`,

`t^k * excess T <= C * excess S * (size g)^(k(k+1)/2) * (floor(log2 N) + 6)^(k(k+5)/2) * h^k`,

where `C` depends on `k` only. `Li.bpe_counts` says the same for a list of words with counts (`WBPE`, `wscore` in Lists/Counts.lean). Up to logarithms this improves the bound with `t^(-3/2)` in Theorem 2 of paper 1, for counts that are whole numbers and for the disjoint count. The logarithm here is that of the length with counts.

To judge the statements, read these definitions.

- `rep x y z` (Scan.lean): replaces the pair `x y` by `z` in one scan from the left. `cnt x y` counts its replacements.
- `RePair s t T` (Algorithm.lean): after `t` steps the word `s` has become the row `T`. Each step takes a pair with the largest count. Step `t` makes the symbol `Sum.inr t`, so the symbol is new. The definition allows steps with count one. A run that stops earlier is also a run in this sense, so the theorems hold for it.
- `Ov.occ x y` and `Ov.RePair s t T` (Overlap/Main.lean): `occ` counts all occurrences of the pair `x y`. In `Ov.RePair` each step takes a pair with the largest `occ` and replaces it by `rep`.
- `blockCnt P T`, `blockRep P z T` (Substring.lean): the number of disjoint matches of the block `P` that one scan from the left finds in `T`, and the word after they are replaced by `z`.
- `Block s m T` (Substring.lean): `s` has become `T` by such steps, and the rules have `m` letters in total. The new letter is any letter that does not occur in the current word.
- `score x y T` and `BPE S t T` (Lists/Row.lean): the matches of the pair in all words together, and the relation "after `t` merges the list `S` has become the rows `T`". Each step takes a pair with the largest score and replaces it by `rep` in every word.
- `Grammar`, `Grammar.size`, `Grammar.exp` (Main.lean): a rule for every variable, a rank that decreases along the rules, the total length of the rules and the word of a variable.

Not covered: the balancing theorem with depth O(log n) named above, the bound for small grammars in the second formula of Theorem 1 of paper 1 for the count with overlaps and for most frequent substrings (Theorem 7 of paper 4 covers the disjoint count), and in the setting of Theorem 2 of paper 1 real weights, the count with overlaps and the second bound for small grammars. Papers 2 and 3 of this study are not covered either. The constant 8001 is far from the best possible.

The proof of `re_pair_ratio` follows paper 1. The differences are small. Only one word of weight one is treated, so the phases with very low scores are not needed. A step may be special without ending a phase. The word is a function on positions, and a state of the algorithm is the set of cuts between tokens that survive.

The modules were first compiled one by one against an existing Mathlib build of the same version. Later `lake build` and `Check.lean` were run to the end on a copy of all these files, with the Mathlib packages already on the machine. A fresh download of Mathlib was not tested. The line `allowNonModules = true` in lakefile.toml is needed: without it Lake 4.37.1 repeats one harmless warning along the import chain, the log grows to several gigabytes and the build ends with a stack overflow. The modules in the folder Overlap repeat some proofs of the other modules for the new kind of run.

The Lean proof was written by Claude Opus 5.6. No human expert has reviewed it. The files are free to use with attribution (MIT license).
