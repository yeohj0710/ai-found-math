# AI-found results in mathematics and computer science

[한국어](README.ko.md) | [Website](https://hyeongjunyeo.vercel.app/en/math) | [Machine-readable index](studies.json)

This repository holds 67 studies whose proofs or constructions were found by AI systems, mostly GPT-6.3 Astra from OpenAI and in one case Claude Opus 5.6 from Anthropic. H. J. Yeo set the goals, ran the AI and publishes the results so that researchers can check and use them. Yeo is a pharmacy student, not a specialist in these fields, and does not claim credit for the proofs.

**No human expert has reviewed any of these results yet.** Read them as preprints that need checking. Each study states what was checked, by what, and what was not.

**You may use, rewrite, correct, extend and publish any of this, as long as you credit HyeongJun Yeo (H. J. Yeo), College of Pharmacy, Yonsei University, and link to this repository or the original paper.** Please also say that an AI found the proof. With that credit, no permission is needed under CC BY 4.0 (code: MIT) ([how to cite](CITATION.cff)).

## Four results to look at first

### 1. [Representing strings in space proportional to their smallest attractor](studies/reachability/README.md)

In a repetitive text, a few marks are enough for every substring to pass through a mark at least once. Let γ be the smallest number of marks needed. This draft proves that every string of length n can be stored in O(γ log n) bits and restored exactly. It has not been peer reviewed.

- Novelty: No claim of being first. After posting this draft, we learned that another researcher had already obtained the same result, so we removed the word “first”. That work is not published yet, so we do not say whose it is. This proof was found with AI, without knowledge of that work.
- Second AI review: Yes. Claude Opus 5.6 re-derived the proof step by step, wrote its own programs and found no gap. It also prepared the published exposition.
- Lean: Size bound only. The size bound (Theorem 4.12) is fully proved in Lean 4, so the space bound and the reachability of γ are machine-checked. The running time of the algorithms (Section 5) and the counting theorem (Theorem 1.2, Section 6) are not formalized. Whether the Lean statement matches the paper still has to be read by a person.
- Paper: [English](studies/reachability/paper/String-Attractor-Representation-EN-HJ-Yeo.pdf), [Korean](studies/reachability/paper/String-Attractor-Representation-KO-HJ-Yeo.pdf). [Study page](https://hyeongjunyeo.vercel.app/en/math/reachability). Videos: [Korean](https://www.youtube.com/watch?v=a3gPUAalTQo), [English](https://www.youtube.com/watch?v=goQWXY2qe6U)

### 2. [A sublogarithmic approximation for the smallest grammar](studies/smallest-grammar/README.md)

The task is to rewrite a long string as a few short rules. Let g be the size of the smallest set of rules. For a string of length n, the new algorithm quickly finds rules at most O(log(n/g) / log log(n/g)) times that size. To our knowledge, this is the first improvement on the general ratio O(log(n/g)). The draft has not been peer reviewed.

- Novelty: To our knowledge, the first improvement on the general approximation ratio O(log(n/g)). This rests on a literature search run with AI. It does not prove priority.
- Second AI review: Yes. Claude Opus 5.6 re-derived the size proofs, wrote its own implementation and found no gap. It read the running time sections without implementing them. A later AI check (GPT-6.3 Astra, 22 December 2026) found one missing case in Section 5.1, on choosing the orders. It is corrected here. The theorems and bounds did not change. Claude Opus 5.6 also prepared the published exposition.
- Lean: Size bounds and polynomial time. Lean 4 proves that one fixed program turns every nonempty string of natural numbers into a grammar that generates it, in polynomial time, with the approximation ratio of Theorem 1.1 and within both upper bounds of Theorem 1.2. The matching lower bound of Theorem 1.2 is proved too. The time is polynomial in the length plus the sum of the letters. Not formalized: the linear running time, the version for compressed input, and the paper's own algorithm. The program in Lean is a simpler polynomial-time algorithm built on the same ideas. Whether the Lean statement matches the paper still has to be read by a person.
- Paper: [English](studies/smallest-grammar/paper/Smallest-Grammar-EN-HJ-Yeo.pdf), [Korean](studies/smallest-grammar/paper/Smallest-Grammar-KO-HJ-Yeo.pdf). [Study page](https://hyeongjunyeo.vercel.app/en/math/smallest-grammar). Videos: [Korean](https://www.youtube.com/watch?v=5hV4oWWqlw4), [English](https://www.youtube.com/watch?v=yMMZvL2wlcE)

### 3. [Tight doubly logarithmic bounds for weighted string attractors](studies/string-attractor/README.md)

When positions have different prices, more marks can cost less. Assuming P ≠ NP, this draft gives matching Θ(log log n) bounds on the best worst-case approximation ratio achievable in polynomial time.

- Novelty: To our knowledge, the first proof that the upper and lower approximation bounds for the weighted problem have the same order. This rests on an AI-run screening of 443 records up to 22 December 2026. It does not prove priority.
- Second AI review: Yes. Claude Opus 5.6 reviewed the manuscript and then the strengthened price bound, and found no fatal error. The text was edited afterwards.
- Paper: [English](studies/string-attractor/paper/Weighted-String-Attractors-EN-HJ-Yeo.pdf), [Korean](studies/string-attractor/paper/Weighted-String-Attractors-KO-HJ-Yeo.pdf). [Study page](https://hyeongjunyeo.vercel.app/en/math/string-attractor). Videos: [Korean](https://www.youtube.com/watch?v=rASPWz7MJaM), [English](https://www.youtube.com/watch?v=vJCne2S8Dt4)

### 4. [Tight approximation bounds for binary pair merges](studies/binary-merge/README.md)

We give matching bounds on the approximation ratio for the number of tokens left in both merge models of Conjecture 38. The lower bound assumes the Exponential Time Hypothesis (ETH).

- Novelty: No claim of being first.
- Second AI review: Partial. Claude Opus 5.5 examined two questions about Lemmas 4 and 10 from an excerpt and found no counterexample. Its review of the full paper did not finish. The AI that found the proof also re-derived the lower bound in a shorter form.
- Paper: [English](studies/binary-merge/paper/Binary-Merge-Approximation-EN-HJ-Yeo.pdf), [Korean](studies/binary-merge/paper/Binary-Merge-Approximation-KO-HJ-Yeo.pdf). [Study page](https://hyeongjunyeo.vercel.app/en/math/binary-merge). Videos: [Korean](https://www.youtube.com/watch?v=R8mNjZTycdo), [English](https://www.youtube.com/watch?v=d3f_KjsehdM)

## The other 63 studies

| Study | Result type | Computer checks | Second AI | Lean | Human expert | Text |
|---|---|---|---|---|---|---|
| [Run-length grammars and unary outputs](studies/grammar-reduction/README.md) | Approximation algorithm and a reduction between two problems | tests | yes | none | none | [PDF](studies/grammar-reduction/paper/Grammar-Reduction-EN-HJ-Yeo.pdf) |
| [Size and depth in bidirectional copying](studies/copy-depth/README.md) | Matching orders | tests | yes | none | none | [PDF](studies/copy-depth/paper/Copy-Depth-EN-HJ-Yeo.pdf) |
| [Deterministic graph decomposition with near-optimal cut expansion](studies/expander-decomposition/README.md) | Deterministic time and cut-expansion bounds | tests | yes | none | none | [Main](studies/expander-decomposition/paper/Deterministic-Cut-Expander-Decomposition-EN-HJ-Yeo.pdf), [Companion](studies/expander-decomposition/paper/Vertex-Dependent-Time-for-Expander-Decomposition-EN-HJ-Yeo.pdf) |
| [A sharp 80% guarantee for three offers in a chosen order](studies/three-offers/README.md) | Sharp guarantee for optimal stopping | proof | yes | full | none | [PDF](studies/three-offers/paper/Three-Offer-Prophet-Inequality-EN-HJ-Yeo.pdf) |
| [The exact first-order cost of uniform lotteries in three-candidate metric voting](studies/three-candidate-lottery/README.md) | Asymptotic expansion and equality cases for worst-case distortion | tests | partial | none | none | [PDF](studies/three-candidate-lottery/paper/Three-Candidate-Lottery-EN-HJ-Yeo.pdf) |
| [One scoring rule for several rivals](studies/joint-score-thresholds/README.md) | Sharp bounds and binary forecast constructions with a matched-panel application | data analysis | partial | none | none | [PDF](studies/joint-score-thresholds/paper/One-Scoring-Rule-for-Several-Rivals-EN-HJ-Yeo.pdf) |
| [A lower bound for online bin packing by branching before the adaptive stage](studies/online-bin-packing-lower-bound/README.md) | Asymptotic lower bound for all deterministic online bin packing algorithms | tests | yes | partial | none | [PDF](studies/online-bin-packing-lower-bound/paper/Online-Bin-Packing-Lower-Bound-EN-HJ-Yeo.pdf) |
| [Height bounds for the lonely runner conjecture](studies/lonely-runner-height/README.md) | Computer-assisted bounds for integer speeds | proof | partial | none | none | [PDF](studies/lonely-runner-height/paper/Lonely-Runner-Height-EN-HJ-Yeo.pdf) |
| [Directed network decomposition with k colours and the girth of digraphs](studies/directed-network-decomposition/README.md) | Graph theorem, sharp up to a constant factor, with a full Lean proof | tests | yes, same model | full | none | [PDF](studies/directed-network-decomposition/paper/Directed-Network-Decomposition-EN-HJ-Yeo.pdf) |
| [Long factors and the approximation ratio of Re-Pair](studies/repair-subpolynomial/README.md) | Upper bound for grammar compression by greedy pair substitution | tests | yes | none | none | [PDF](studies/repair-subpolynomial/paper/Re-Pair-Subpolynomial-EN-HJ-Yeo.pdf) |
| [How far Re-Pair can be from the smallest grammar](studies/re-pair-grammars/README.md) | Improved upper bound and larger lower bound for the approximation ratio of Re-Pair | tests | yes | partial | none | [Main](studies/re-pair-grammars/paper/common-cuts/Re-Pair-Common-Cuts-EN-HJ-Yeo.pdf), [Companion 1](studies/re-pair-grammars/paper/lower/Superlogarithmic-Loss-for-Re-Pair-EN-HJ-Yeo.pdf), [Companion 2](studies/re-pair-grammars/paper/perfect/Perfect-Subtrees-in-Re-Pair-EN-HJ-Yeo.pdf), [Companion 3](studies/re-pair-grammars/paper/cube-root/Re-Pair-Cube-Root-EN-HJ-Yeo.pdf) |
| [A polynomial lower bound for global Greedy on binary strings](studies/greedy-polynomial/README.md) | Polynomial lower bounds and an alphabet reduction for global Greedy | tests | yes | none | none | [PDF](studies/greedy-polynomial/paper/Greedy-Polynomial-EN-HJ-Yeo.pdf) |
| [Sharp flow-cut gaps for skew multicut and directed linear cut](studies/ordered-cuts/README.md) | Matching distance-LP bounds, deterministic rounding and applications | tests | yes | partial | none | [PDF](studies/ordered-cuts/paper/Ordered-Cuts-EN-HJ-Yeo.pdf) |
| [Logarithmic loss for directed low-diameter decompositions of minor-free graphs](studies/directed-ldd-minor-free/README.md) | Improved upper bound and randomized algorithm for a restricted graph class | tests | yes | none | none | [PDF](studies/directed-ldd-minor-free/paper/Directed-LDD-Minor-Free-EN-HJ-Yeo.pdf) |
| [Deterministic Single-Source Bottleneck Paths in Directed Graphs](studies/directed-bottleneck-paths/README.md) | Deterministic upper bound for exact single-source bottleneck paths | tests | yes | none | none | [PDF](studies/directed-bottleneck-paths/paper/Directed-Bottleneck-Paths-EN-HJ-Yeo.pdf) |
| [Deterministic near-linear construction of directed low-diameter decompositions](studies/deterministic-directed-ldd/README.md) | Graph algorithm with a deterministic construction and a proof of the time bound | tests | yes | none | none | [PDF](studies/deterministic-directed-ldd/paper/Deterministic-Directed-LDD-EN-HJ-Yeo.pdf) |
| [Strong directed low-diameter decompositions in expected near-linear time](studies/strong-directed-ldd/README.md) | Randomized graph algorithm with strong diameter and a simultaneous incident-arc probability bound | tests | yes | none | none | [PDF](studies/strong-directed-ldd/paper/Strong-Directed-LDD-EN-HJ-Yeo.pdf) |
| [Induced directed path covers of polylogarithmic width](studies/induced-directed-path-covers/README.md) | Deterministic graph construction and a lower bound on the necessary number of copies | tests | yes | none | none | [PDF](studies/induced-directed-path-covers/paper/Induced-Directed-Path-Covers-EN-HJ-Yeo.pdf) |
| [Tokens left by greedy byte-pair encoding](studies/greedy-bpe/README.md) | Matching worst-case bounds and an explicit binary construction | tests | yes | none | none | [PDF](studies/greedy-bpe/paper/Greedy-BPE-Residual-Length-EN-HJ-Yeo.pdf) |
| [The approximation ratio of LongestMatch under different occurrence choices](studies/longest-match/README.md) | Upper bound, matching logarithmic orders and an exact order on three runs | tests | yes | none | none | [PDF](studies/longest-match/paper/LongestMatch-EN-HJ-Yeo.pdf) |
| [Sharp false discovery rates for Gaussian BH with a lower eigenvalue bound](studies/gaussian-bh-eigenvalue/README.md) | Sharp asymptotic equivalent | tests | yes | none | none | [PDF](studies/gaussian-bh-eigenvalue/paper/Gaussian-BH-Eigenvalue-EN-HJ-Yeo.pdf) |
| [Directed girth when a minimum feedback vertex set contains a cycle](studies/cyclic-feedback/README.md) | Extremal theorem, simultaneous ordered cut bound and exchange estimates | tests | yes | partial | none | [PDF](studies/cyclic-feedback/paper/Cyclic-Feedback-EN-HJ-Yeo.pdf) |
| [Limits of recursive sparse cuts in directed graphs](studies/directed-cut-limits/README.md) | Matching worst-case orders for recursive cut rules, with constructions | tests | yes | none | none | [Main](studies/directed-cut-limits/paper/recursive-cuts/Recursive-Cuts-EN-HJ-Yeo.pdf), [Companion 1](studies/directed-cut-limits/paper/directed-girth/Directed-Girth-EN-HJ-Yeo.pdf), [Companion 2](studies/directed-cut-limits/paper/lopsided-expansion/Lopsided-Expansion-EN-HJ-Yeo.pdf) |
| [Two-Cell Decoding of Exact Distances in Sparse Graphs](studies/two-cell-distances/README.md) | Space lower bounds for exact distances and a time lower bound for a class of ordered searches | tests | yes | none | none | [PDF](studies/two-cell-distances/paper/Two-Cell-Distances-EN-HJ-Yeo.pdf) |
| [Steiner Hopsets on Unweighted Graphs with a Prescribed Number of Hops](studies/folded-hopsets/README.md) | Matching edge exponents for bounded-hop distance networks on a family of unweighted graphs | tests | yes | none | none | [PDF](studies/folded-hopsets/paper/Folded-Hopsets-EN-HJ-Yeo.pdf) |
| [The worst Gaussian BH false discovery rate for a growing number of tests](studies/gaussian-bh-finite-families/README.md) | Sharp asymptotic equivalent and matching order bounds | tests | yes | none | none | [PDF](studies/gaussian-bh-finite-families/paper/Gaussian-BH-for-Finite-Families-EN-HJ-Yeo.pdf) |
| [Excess false discovery rates in Gaussian Storey testing](studies/gaussian-storey-excess/README.md) | Matching upper and lower orders for the excess above a fixed limit | tests | yes | none | none | [PDF](studies/gaussian-storey-excess/paper/Gaussian-Storey-Excess-EN-HJ-Yeo.pdf) |
| [Sharp global-null asymptotics for the capped Gaussian Storey procedure](studies/gaussian-storey-global/README.md) | A sharp second-order coefficient, examples attaining it asymptotically and a localized Gaussian Simes inequality | tests | yes | none | none | [PDF](studies/gaussian-storey-global/paper/Gaussian-Storey-Global-EN-HJ-Yeo.pdf) |
| [A two-thirds logarithmic exponent for the false discovery rate of Gaussian Benjamini-Hochberg testing](studies/gaussian-bh-power/README.md) | A uniform asymptotic upper bound for polynomially growing families | tests | yes | none | none | [PDF](studies/gaussian-bh-power/paper/Gaussian-BH-Power-EN-HJ-Yeo.pdf) |
| [Finite Gaussian BH bounds at nominal levels 0.05 and 0.10](studies/gaussian-bh-nominal-levels/README.md) | Finite-sample bounds with integer certificates | proof | yes | none | none | [PDF](studies/gaussian-bh-nominal-levels/paper/Gaussian-BH-Nominal-Levels-EN-HJ-Yeo.pdf) |
| [A Square-Root Log Barrier for Ordered Shortest-Path Recursion](studies/ordered-shortest-paths/README.md) | Lower bound for a class of algorithms, with a matching hierarchy construction | tests | yes | none | none | [PDF](studies/ordered-shortest-paths/paper/Ordered-Shortest-Paths-EN-HJ-Yeo.pdf) |
| [The Exact Cost of Implicit Distance-Ordered Recursion](studies/implicit-distance-order/README.md) | Matching upper and lower bounds for constructing an ordered hierarchy | tests | yes | none | none | [PDF](studies/implicit-distance-order/paper/Implicit-Distance-Order-EN-HJ-Yeo.pdf) |
| [The Cost of Reusing Local Distances in Ordered Shortest-Path Recursion](studies/local-distance-reuse/README.md) | Conditional lower bounds with a matching construction for the one-register rule | tests | yes | none | none | [PDF](studies/local-distance-reuse/paper/Local-Distance-Reuse-EN-HJ-Yeo.pdf) |
| [Directed shortest paths with few short undirected cycles](studies/few-short-cycles/README.md) | Upper bound for a class of graphs | tests | yes | none | none | [PDF](studies/few-short-cycles/paper/Shortest-Paths-Few-Short-Cycles-EN-HJ-Yeo.pdf) |
| [An unbounded gap between SET-VC and PERT-VC](studies/set-vc-pert-vc/README.md) | Separation of two dimensions in learning theory | tests | yes | none | none | [PDF](studies/set-vc-pert-vc/paper/Unbounded-Gap-Between-SET-VC-and-PERT-VC-EN-HJ-Yeo.pdf) |
| [Reducing directed low-diameter decompositions to two Hamiltonian cycles](studies/directed-cycle-decompositions/README.md) | Equivalence of two problems and a logarithmic bound for products of cycles | tests | yes | none | none | [PDF](studies/directed-cycle-decompositions/paper/Directed-Cycle-Decompositions-EN-HJ-Yeo.pdf) |
| [Counting optimal layouts for ten and eleven squares](studies/plus/README.md) | Maximum proved | tests | yes | none | none | [PDF](studies/plus/paper/packing.pdf) |
| [Peaks in the counts of independent sets by size](studies/peaks/README.md) | Matching orders | tests | partial | none | none | [PDF](studies/peaks/paper/peaks.pdf) |
| [The maximum side sum at a common orientation](studies/common-angle/README.md) | Maximum proved | tests | none | none | none | [PDF](studies/common-angle/paper/CommonAngle-EN-HJ-Yeo.pdf) |
| [When popular winners leave voters unrepresented](studies/weak-sw-jr/README.md) | Complexity proved | tests | none | none | none | [PDF](studies/weak-sw-jr/paper/Weak-SW-JR-EN-HJ-Yeo.pdf) |
| [Preserving representation one swap at a time](studies/ejr/README.md) | Improved upper bound | tests | none | none | none | [PDF](studies/ejr/paper/EJR-EN-HJ-Yeo.pdf) |
| [Five squares in a unit square have a maximum side product of 1/108, even with rotation](studies/five-squares/README.md) | Maximum proved | proof | none | none | none | [PDF](studies/five-squares/paper/FiveSquares-EN-HJ-Yeo.pdf) |
| [A tilted square and the sum of sides](studies/side-sum/README.md) | Lower bound | tests | none | none | none | [PDF](studies/side-sum/paper/SideSum-EN-HJ-Yeo.pdf) |
| [Can a small tilt help?](studies/rotation/README.md) | Local result | tests | partial | none | none | [PDF](studies/rotation/paper/rotation.pdf) |
| [Choosing Success Probabilities for Targets and Promises](studies/target-probability/README.md) | Optimality criterion | tests | none | none | none | [PDF](studies/target-probability/paper/Targets-EN-HJ-Yeo.pdf) |
| [Four ways to place nine disks](studies/nine/README.md) | Maximum proved | proof | yes | none | none | [note](studies/nine/code/proof.md) |
| [Fourteen tiles and a missing square](studies/grid14/README.md) | Maximum proved | proof | yes | none | none | [note](studies/grid14/code/proof.md) |
| [Nine squares with four side by side](studies/four-chain/README.md) | Maximum proved | proof | none | none | none | [PDF](studies/four-chain/paper/FourChain-EN-HJ-Yeo.pdf) |
| [Can tilting one of ten squares push the sum above 3?](studies/ten-squares/README.md) | Partial result | proof | none | none | none | [PDF](studies/ten-squares/paper/TenSquares-EN-HJ-Yeo.pdf) |
| [What if all ten squares tilt by at least 12°?](studies/walls/README.md) | Partial result | constants | none | none | none | [PDF](studies/walls/paper/BoundaryTilts-EN-HJ-Yeo.pdf) |
| [When adding stones preserves the winner in seven-pile Nim](studies/nim-shifts/README.md) | Partial result | proof | none | none | none | [PDF](studies/nim-shifts/paper/NimShifts-EN-HJ-Yeo.pdf) |
| [Seven disks by ruler and compass](studies/seven/README.md) | Maximum proved | proof | yes | none | none | [note](studies/seven/code/proof.md) |
| [Six disks and one mirror line](studies/six/README.md) | Maximum proved | proof | yes | none | none | [note](studies/six/code/proof.md) |
| [Three sizes for twelve squares](studies/all12/README.md) | Maximum proved | proof | yes | none | none | [note](studies/all12/code/proof.md) |
| [Thirteen squares and five further bounds](studies/lock/README.md) | Maximum and bounds | proof | yes | none | none | [note](studies/lock/code/proof.md) |
| [Eight disks and a symmetry change](studies/eight/README.md) | Maximum proved | proof | yes | none | none | [note](studies/eight/code/proof.md) |
| [Five disks of unequal size](studies/five/README.md) | Maximum proved | proof | yes | none | none | [note](studies/five/code/proof.md) |
| [How many rules for nine squares?](studies/strategies/README.md) | Lower bound | proof | none | none | none | [note](studies/strategies/code/README.md) |
| [From five to thirty equilateral triangles](studies/tri/README.md) | Lower bound | proof | yes | none | none | [PDF](studies/tri/paper/tri.pdf) |
| [Optimal schedules for MKT01, MKT02 and MKT04](studies/mkt/README.md) | Minimum proved | proof | none | none | none | [PDF](studies/mkt/paper/MKT-EN-HJ-Yeo.pdf) |
| [Seven squares in a box](studies/packing/README.md) | Maximum proved | proof | yes | none | none | [note](studies/packing/code/proof.md) |
| [An optimal two-vehicle schedule for MKT05](studies/mkt05/README.md) | Minimum proved | proof | none | none | none | [PDF](studies/mkt05/paper/MKT05-EN-HJ-Yeo.pdf) |
| [Two sizes for three disks, one for four](studies/circles/README.md) | Maximum proved | proof | yes | none | none | [note](studies/circles/code/proof.md) |

How to read the columns:

- **Computer checks.** "Proof" means the argument depends on a finite computation that you can re-run. "Tests" means the programs only try examples and the proof stands or falls on its own. "Constants" means the programs only confirm numerical comparisons. "Data analysis" means the proofs stand on their own and the empirical results depend on the computations.
- **Second AI.** Whether a different AI model reviewed the argument. "Partial" means it looked only at selected questions. An AI review is not peer review.
- **Lean.** Whether the result is formalized in the Lean proof assistant.
- **Human expert.** Whether a specialist has checked it.

These 63 studies make no priority claim. Several improve values in published tables, and each study page says which table and when it was read.

## Check the results yourself

You need Python 3.10 or later. Forecast scoring requires Python 3.11 or later. A few checks also use Node.js, NumPy, SciPy and SymPy. Run `python -m pip install sympy numpy scipy` for the new review programs.

```sh
git clone https://github.com/yeohj0710/ai-found-math.git
cd ai-found-math
python run_checks.py              # every quick check, a few minutes
python run_checks.py five-squares # one study
python run_checks.py --slow       # also the long and compiled ones (C++ and Rust)
```

On 22 December 2026 all checks for the 33 studies then available, including the slow checks, passed on a clean copy under Windows 11 with Python 3.13. The eight programs for [expander decomposition](studies/expander-decomposition/code/README.md) ran successfully on a separate copy on 25 December 2026. On 26 December 2026 the programs for [three offers](studies/three-offers/code/README.md), [three-candidate lotteries](studies/three-candidate-lottery/code/README.md), [forecast scoring](studies/joint-score-thresholds/code/README.md), [online bin packing](studies/online-bin-packing-lower-bound/code/README.md) and [the lonely runner problem](studies/lonely-runner-height/code/README.md) ran on separate copies. On 28 December 2026 the programs of the eleven studies added that day passed on separate copies. The finite scan for the lonely runner problem requires a C++17 compiler. Each study distinguishes computations used in the proof from supporting tests.

## What is in each folder

`studies/<name>/` contains a README with the status, `paper/` with the English and Korean PDFs and their TeX or Typst source, `code/` with programs and certificates, and `figure.svg`. Eleven early studies have a plain proof note (`code/proof.md`) or an older note format instead of a typeset paper. Videos stay on YouTube and are linked. Playlists: [Korean](https://www.youtube.com/playlist?list=PLS1S0xOo9-oE), [English](https://www.youtube.com/playlist?list=PLeaQWW7UsNqo).

The square, disk and triangle packing results first appeared in [packing-products](https://github.com/yeohj0710/packing-products), which keeps the original archives byte for byte with a timestamp.

## Permanent copy

The version of 22 December 2026 with all 33 studies is archived at Software Heritage as [`swh:1:dir:11709e8a3da3f6a09cc5b79bddc0b97a6b55776e`](https://archive.softwareheritage.org/swh:1:dir:11709e8a3da3f6a09cc5b79bddc0b97a6b55776e;origin=https://github.com/yeohj0710/ai-found-math;visit=swh:1:snp:4a62e07e958468901fa7031c33c30b03b461c2af;anchor=swh:1:rev:85ce9a52cb1671ac78b5012f6cbb0fab98e5d1b1). Archiving is not a review. Later corrections appear only in this repository until it is archived again.

## Corrections

Please [open an issue](https://github.com/yeohj0710/ai-found-math/issues) with the study, the page or line, and the missing step or counterexample. Confirmed gaps will be marked in the status of that study. If you verify a result, that is just as useful to know. See [CONTRIBUTING](CONTRIBUTING.md).

## License

Papers, text and figures: [CC BY 4.0](LICENSE). Code: [MIT](LICENSE-CODE). Music and voices in the videos, embedded fonts and other authors' benchmark data are not covered. [ForecastBench data and adaptations](studies/joint-score-thresholds/SOURCES.md) use [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). See [NOTICE](NOTICE.md).
