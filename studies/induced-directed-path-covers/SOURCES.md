# Sources and attribution

The proof gives all arguments for both the construction and the lower bound. No outside theorem is used as a premise.

1. Bernhard Haeupler, Yonggang Jiang and Thatchaphol Saranurak. [Combinatorial Minimum Cost Flow in Almost-Linear Time on Dense Graphs](https://arxiv.org/abs/2610.32556). Public preprint submitted on 23 October 2026. Their [Primitive 2](https://arxiv.org/pdf/2610.32556#page=9) explicitly asks for polylogarithmic width. [Definition 3.3 and Lemma 3.4](https://arxiv.org/pdf/2610.32556#page=16) specify the projected path cover with a strong diameter guarantee. Lemma 3.4 gives covered length qd, diameter d exp(O(1/ε)), width q n^{O(ε)} and time q m^{1+o(ε)} in its stated range. Their Appendix B uses multiplicative prices and concatenation. The present proof uses an exponential cost on leaf multiplicities, handles both overlaps of a central expansion together and connects each tail occurrence to just the earliest eligible head.
2. Bernhard Haeupler, Yonggang Jiang and Thatchaphol Saranurak. [Deterministic Negative-Weight Shortest Paths in Nearly Linear Time via Path Covers](https://arxiv.org/abs/2511.08551). STOC 2026, peer-reviewed conference paper. See the introduction of projected path covers and induced components. The new statement bounds copies of every vertex and arc.
3. Karl Bringmann, Nick Fischer, Bernhard Haeupler and Rustam Latypov. [Near-Optimal Directed Low-Diameter Decompositions](https://doi.org/10.4230/LIPIcs.ICALP.2025.35). ICALP 2025, peer-reviewed conference paper. The [full version](https://arxiv.org/abs/2502.05687) gives background on lopsided cuts and multiplicative weight updates.
4. Jason Li. [Deterministic Padded Decompositions and Negative-Weight Shortest Paths](https://arxiv.org/abs/2511.07859). STOC 2026, peer-reviewed conference paper. Theorem 3 discusses ordered overlapping pieces and changes along paths. The [STOC 2026 program](https://acm-stoc.org/stoc2026/toc.html) lists both STOC papers.
5. Khoi Duong. [Size-Sensitive Padded Decompositions for Faster Deterministic Negative-Weight Shortest Paths](https://arxiv.org/abs/2609.05590). Public preprint, version 2. See Section 4 on size-sensitive padding.

On 30 December 2026 (Korea time) searches included arXiv titles and full text, Hexagon, Zenodo, GitHub and Lean-related results, with particular attention to the preceding six weeks. Terms included bounded-width path cover, polylogarithmic width, induced path cover, strong diameter, directed low-diameter decomposition and the paper number 2610.32556. No equivalent upper bound was found in the returned material. These searches do not establish priority.

The checker, its generated inputs and the diagram were created for this study. The sources use Typst with Libertinus Serif and New Computer Modern Math and static Pretendard for Korean. Font subsets are embedded in the PDFs. No standalone fonts, third-party program, paper or dataset are included in the source or checker directories. See [Typst](https://github.com/typst/typst), [Libertinus](https://github.com/alerque/libertinus), [New Computer Modern](https://ctan.org/pkg/newcomputermodern) and [Pretendard](https://github.com/orioncactus/pretendard) for licenses.

Human expert review: None yet.

## 선행 연구

Haeupler, Jiang, Saranurak은 arXiv:2610.32556의 두 번째 도구 설명과 보조정리 3.4에서 기존 상한을 제시하고 복사 수를 로그의 고정된 거듭제곱 이내로 제한할 수 있는지 물었습니다. q가 고정된 경우 목표 지름을 늘리지 않고 이 상한을 얻었습니다. arXiv, Hexagon, Zenodo, GitHub와 Lean 관련 자료를 검색했지만 같은 결과는 찾지 못했습니다. 빠진 문헌이 있을 수 있습니다.
