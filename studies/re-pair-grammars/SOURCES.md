# Prior work and materials

# Common cuts and the approximation ratio of Re-Pair

## Sources and attribution

### Proof and comparison bounds

- [Larsson and Moffat, Offline Dictionary-Based Compression](https://avadeaux.net/larsson.dogma.net/dcc99.pdf), DCC 1999, Section 2.2. The pair replacement algorithm. [Publication](https://doi.org/10.1109/DCC.1999.755679).
- [Charikar et al., The Smallest Grammar Problem](https://shelat.khoury.northeastern.edu/dl/GrammarIEEE.pdf), IEEE Transactions on Information Theory 51(7), 2554-2576, 2005. Sections VI.D and VI.G, especially Theorem 9, give the earlier global bound and distinguish longest maximum-frequency substrings from pairs. The paper uses the same total length convention. [Publication](https://doi.org/10.1109/TIT.2005.850116).
- [Bannai, Hirayama, Hucke, Inenaga, Jeż, Lohrey and Reh, The Smallest Grammar Problem Revisited](https://arxiv.org/abs/1908.06428), Section 3.3, Theorem 3.7 and the paragraph after its proof. The binary lower bound extends to the pair rule. [Publication](https://doi.org/10.1109/TIT.2020.3038147). See also the earlier [Hucke, Jeż and Lohrey paper](https://arxiv.org/abs/1703.06061).
- [Furuya, Takagi, Nakashima, Inenaga, Bannai and Kida, MR-RePair](https://arxiv.org/abs/1811.04596), Lemmas 2 and 3. They analyze most frequent pairs via maximal repeats of the current string. The proof here tracks cuts across stages in the expansion trees of a fixed input grammar.
- [Sakai, Ohno, Goto, Takabatake, I and Sakamoto](https://arxiv.org/abs/1811.01472), Lemmas 3 and 4, provide related background on simulating substitutions through grammar rules. This proof works directly with the copies of the original variables.
- [Nidhögg, The Left Ripple of Byte-Pair Encoding](https://arxiv.org/abs/2611.13061), Lemma 8, for projection on intervals with surviving endpoints. The proof for the fixed substitution lists used here is included.
- [Sennrich, Haddow and Birch, Neural Machine Translation of Rare Words with Subword Units](https://aclanthology.org/P16-1162/), Section 3.2. This explains frequency-weighted word types and the restriction against merging across word boundaries.

### Scope of related results

- [Kozma and Voderholzer](https://arxiv.org/abs/2411.08671) and [Baliga, Xie and Byju](https://arxiv.org/abs/2611.08671v3) analyze savings from a bounded merge list. See also the [fixed-alphabet guarantees](https://arxiv.org/abs/2611.07346v3) and [hardness of approximating remaining token counts](https://arxiv.org/abs/2611.13568). The paper here bounds the absolute weighted excess on the training words in terms of their grammar size.
- [Hucke on Greedy](https://arxiv.org/abs/2609.12106) uses a different selection objective. [Unary words](https://www.mdpi.com/1999-4893/14/2/65), [Fibonacci words](https://doi.org/10.4230/LIPIcs.CPM.2022.26) and [words with few runs](https://zenodo.org/records/24569349) have separate analyses.
- [Navarro and Russo](https://users.dcc.uchile.cl/~gnavarro/ps/dcc08.3.pdf) give related background on pair spellings and frequency thresholds. The public studies on [smallest grammars](https://github.com/yeohj0710/ai-found-math/tree/main/studies/smallest-grammar) and [binary pair merges](https://github.com/yeohj0710/ai-found-math/tree/main/studies/binary-merge) provided background. No result from those two studies is assumed.

### Files and reproduction

The proof, source files and check in this directory were prepared for this study. The overview figure shows the example in Section 8. Its scores are obtained by weighing the words abcd, za, zab, zabc and zabcd by 1, 1, 1, 1 and 8. No third-party datasets, source code, graphics or standalone font files are distributed. The Python check generates its own inputs.

The paper sources use Typst, with New Computer Modern for Latin text and mathematics and static Pretendard for Korean. The PDFs embed font subsets. The [New Computer Modern distribution](https://ctan.org/pkg/newcomputermodern) lists the GUST Font License and GPLv3 with the font exception, depending on the face. [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) uses the SIL Open Font License 1.1. To match the Korean PDF, expose only the static versions of the Pretendard faces to the compiler. All references are in `paper/references.typ` and the layout is in `paper/style.typ`. With the fonts available, compile each main file from the paper directory.

```text
typst compile Re-Pair-Common-Cuts-EN-HJ-Yeo.typ
typst compile Re-Pair-Common-Cuts-KO-HJ-Yeo.typ
```

The included PDFs were produced with the Typst Python binding 0.15.2. See `code/README.md` for verification commands.

# A superlogarithmic lower bound for Re-Pair on binary strings

## Prior work and materials

- D. Hucke, A. Jeż and M. Lohrey, [Approximation ratio of RePair](https://arxiv.org/pdf/1703.06061), Section 3 and Theorem 1. The proof uses binary prefixes as run lengths and explains why the lower bound applies to digrams.
- H. Bannai, M. Hirayama, D. Hucke, S. Inenaga, A. Jeż, M. Lohrey and C. P. Reh, [The smallest grammar problem revisited](https://arxiv.org/pdf/1908.06428), pp. 12 to 15, Theorem 3.7. This is the source of the earlier binary run example and the checkpoint method discussed in Section 2.
- Anonymous, [The worst-case approximation ratio of Re-Pair on strings with few runs](https://doi.org/10.5281/zenodo.24569349), 26 November 2026, Theorem 1 and Corollary 5. The bound for few runs uses disjoint scoring. Its argument bounding the sum of logarithms of maximum run lengths is used with attribution and proved again here.
- L. Kozma and J. Voderholzer, [Theoretical analysis of byte-pair encoding](https://arxiv.org/pdf/2411.08671), version 2, p. 3. This reports the earlier ratio interval and discusses the different stopping criteria.
- A. Jeż, [Approximation of grammar-based compression via recompression](https://arxiv.org/pdf/1301.5842), Section 2.2, Lemma 4. This is the random bipartition used in the full-scan comparison. The proof here counts ordinary pair moves, including on equal-letter runs.
- K. Baliga, A. Xie and A. Byju, [Greedy BPE with Replacement Counts Achieves the Tight Approximation Ratio (1 − exp(−2))/2](https://arxiv.org/pdf/2611.08671), version 3, p. 20, for the distinction between the number of tokens saved and the remaining length.

The construction, diagram and tests use no external datasets or third-party program files. The benchmark in Section 16 is a substitution into a stated function of length and grammar size. No result about the validity of that benchmark is assumed. The proof is independent of the tests.

Both main Typst sources use `layout.typ`, `diagram.typ` and `references.typ` from the paper directory. Build each main source with Typst 0.15.2, the static Pretendard font family ([SIL Open Font License 1.1](https://github.com/orioncactus/pretendard/blob/main/LICENSE)), and the fonts shipped with Typst. The PDFs embed font subsets. The compiler and font packages are not included. The standalone SVG is an overview of the two-offset example.

# Perfect subtrees in Re-Pair grammars

## Prior work and materials

- D. Hucke, A. Jeż and M. Lohrey, [Approximation ratio of RePair](https://arxiv.org/pdf/1703.06061), Section 3. The distinction between digrams and longer replacements matters for specifying the algorithm.
- H. Bannai, M. Hirayama, D. Hucke, S. Inenaga, A. Jeż, M. Lohrey and C. P. Reh, [The smallest grammar problem revisited](https://arxiv.org/pdf/1908.06428), Section 3, especially Theorem 3.7 and the discussion of the pair version. The power-building example motivates asking which kinds of binary trees could give large losses.

The width and grammar estimates in this study are proved in full. The proofs do not depend on computer calculations. The examples for the checks are generated by the program and require no external data. No third-party code is included.

Build each of the two main Typst sources with Typst 0.15.2. They share `layout.typ` and `references.typ` in the paper folder. The PDFs embed subsets of static Pretendard ([SIL Open Font License 1.1](https://github.com/orioncactus/pretendard/blob/main/LICENSE)) and fonts shipped with Typst. Font packages and the compiler are not included.

# Re-Pair and the cube root of the length

## Prior work and materials

- M. Ganardi, A. Jeż and M. Lohrey, [Balancing straight-line programs](https://arxiv.org/abs/1902.03568), J. ACM 68(4), article 27, 2021. [Publication](https://doi.org/10.1145/3457389). Every straight-line grammar of size g for a word of length n has an equivalent one of size O(g) and depth O(log n). The corollary uses this. The theorems do not.
- The first paper of this study. Replay between surviving cuts, the falling counts and the descent through the grammar come from it. The term with the square of the grammar size is removed here.

The PDFs were made from the two Markdown files with KaTeX. No outside data or code is included.

# Further prior work

Added on 28 December 2026 after a second literature search.

- [Mieno, Inenaga and Horiyama](https://arxiv.org/abs/2202.08447) prove that Re-Pair is optimal on Fibonacci words. This concerns particular inputs, not the worst case.

# 선행 연구

상한 O((n/log n)^(2/3))은 Charikar 등(2005)이, 하한 Ω(log n / log log n)은 Bannai 등이 이진 문자열까지 포함해 증명했습니다. 이 저장소의 앞선 연구를 비롯해 다른 알고리즘에는 더 좋은 근사비가 알려져 있지만 Re-Pair에 관한 결과는 아닙니다. 이 연구 말고 Re-Pair의 상한이나 하한을 먼저 개선한 연구는 찾지 못했습니다. 조사만으로 우선권을 판단할 수는 없습니다. 논문 제목과 정리 번호는 위의 영문 목록에 있습니다.
