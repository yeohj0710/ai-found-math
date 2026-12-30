# Prior work and materials

The proof is self-contained. No numerical result in the proof uses an external theorem. The comparisons below are for context.

- M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai and A. Shelat, [The Smallest Grammar Problem](https://doi.org/10.1109/TIT.2005.850116), IEEE Transactions on Information Theory 51(7), 2554–2576, 2005, peer-reviewed journal article. [Author copy](https://shelat.khoury.northeastern.edu/dl/GrammarIEEE.pdf), sections VI.D and VI.E. Theorem 9 gives the general O((n/log n)^(2/3)) bound, and Theorem 10 gives the Ω(log log n) LongestMatch lower bound. Section VI.E explains the terminal-piece representation. Section 2 of this paper proves the necessary facts for the stated choice of disjoint occurrences.
- H. Bannai, M. Hirayama, D. Hucke, S. Inenaga, A. Jeż, M. Lohrey and C. P. Reh, [The Smallest Grammar Problem Revisited](https://doi.org/10.1109/TIT.2020.3038147), IEEE Transactions on Information Theory, peer-reviewed journal article. The [author version](https://arxiv.org/abs/1908.06428) discusses the gap for global algorithms in its conclusion.
- D. Hucke and C. P. Reh, [Approximation Ratios of RePair, LongestMatch and Greedy on Unary Strings](https://doi.org/10.3390/a14020065), Algorithms 14(2), 65, 2021, peer-reviewed journal article. [Section 5](https://www.mdpi.com/1999-4893/14/2/65) treats a single-letter alphabet.
- D. Hucke, [A Non-constant Lower Bound for Grammar-Based Compression with Greedy](https://arxiv.org/abs/2609.12106), preprint, 2026, uses a different objective.

A longest word with two disjoint occurrences satisfies the maximality condition M3 of Charikar et al. because no longer word occurs twice disjointly. Section VI.D of their paper specifies a scan from the left. Theorem 1 allows that scan and also disjoint subfamilies of size at least two. Theorems 2 and 3 study the freedom to choose a maximum family, including choices with occurrences inside a longer run. Their lower bounds do not transfer to the fixed left scan. The proof of Theorem 2 gives a constant ratio for that scan on these inputs.

Searches on 30 December 2026 in Korean local time included arXiv, the Dagstuhl series and indexed Hexagon, Zenodo, GitHub and Lean pages, with extra date filters for the preceding six weeks. Search terms included LongestMatch, longest match, global compression, smallest grammar, subpolynomial, approximation ratio, uniform random placement, three runs, binary inputs and superlogarithmic lower bounds. The results examined did not contain another general bound of this strength or matching results on maximum occurrence choices. Index coverage is incomplete. No priority claim follows.

## Files and licenses

The diagrams are original. All inputs are generated locally by the included programs. No publication, external data file or standalone font is bundled. The paper sources use Typst 0.15.2 and share style.typ, figures.typ and references.typ. With static Pretendard available, run in the paper directory

```text
typst compile LongestMatch-EN-HJ-Yeo.typ
typst compile LongestMatch-KO-HJ-Yeo.typ
```

The PDFs embed font subsets. [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) and [Libertinus](https://github.com/alerque/libertinus/blob/master/OFL.txt) use the SIL Open Font License 1.1. [New Computer Modern](https://ctan.org/pkg/newcomputermodern) lists the GUST Font License and GPL with the font exception, depending on the face. The overview SVG uses a system font.

## 선행 연구

Charikar 등은 2005년에 전역 알고리즘의 상한 O((n/log n)^(2/3))과 왼쪽부터 훑는 LongestMatch의 하한 Ω(log log n)을 보였습니다. 이번 상한은 그 논문의 단말 기호 조각에 관한 관찰을 이용해 치환하고도 긴 부분이 남는 자리의 수를 제한합니다. 이번 하한은 중간에서 치환하는 선택의 효과를 보여 줍니다. arXiv와 검색에 잡히는 Hexagon, Zenodo, GitHub, Lean 자료에서 같은 결과를 찾지 못했습니다. 이 검색이 우선권을 보장하지는 않습니다.
