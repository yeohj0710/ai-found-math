# Sources and attribution

The proof supplies all mathematical arguments for the algorithm and its bounds. No external theorem is used as a premise.

1. Aaron Bernstein, Danupon Nanongkai and Christian Wulff-Nilsen. [Negative-Weight Single-Source Shortest Paths in Near-linear Time](https://doi.org/10.1109/FOCS54457.2022.00063). FOCS 2022, peer-reviewed conference paper. Background on directed ball decompositions.
2. Karl Bringmann, Alejandro Cassis and Nick Fischer. [Negative-Weight Single-Source Shortest Paths in Near-Linear Time: Now Faster!](https://doi.org/10.1109/FOCS57990.2023.00038). FOCS 2023, peer-reviewed conference paper. [Full version, Theorem 5](https://arxiv.org/pdf/2304.05279#page=5) gives efficient strong sampling with O(log³ n) loss. Its time bound is better than the time bound here.
3. Karl Bringmann, Nick Fischer, Bernhard Haeupler and Rustam Latypov. [Near-Optimal Directed Low-Diameter Decompositions](https://doi.org/10.4230/LIPIcs.ICALP.2025.35). ICALP 2025, peer-reviewed conference paper. [Full version](https://arxiv.org/abs/2502.05687), Section 1.1 discusses strong existence, and Section 6 gives a near-linear weak sampler. We adapt the light-ball phases and scale choices, including the principle of sampling potential centers and testing a smaller ball. The new central growth with two radius ranges preserves intrinsic paths. The analysis gives simultaneous protection of short incident arcs.
4. Jason Li, Connor Mowry and Satish Rao. [Faster Negative-Weight Shortest Paths and Directed Low-Diameter Decompositions](https://doi.org/10.1137/1.9781611978971.104). SODA 2026, peer-reviewed conference paper. [Full version](https://arxiv.org/abs/2510.22721), Section 2, uses weak diameter. The result here concerns strong diameter and makes no claim of improving the time for weak diameter.
5. Bernhard Haeupler, Yonggang Jiang and Thatchaphol Saranurak. [Combinatorial Minimum Cost Flow in Almost-Linear Time on Dense Graphs](https://arxiv.org/abs/2610.32556). Public preprint. Definition 3.3 and Lemma 3.4 use strong diameter for components of a path cover with copied vertices. Our sampler produces a deletion set in the input graph.

Searches on 29 and 30 December 2026 (Korea time) included arXiv, Hexagon, Zenodo, GitHub and Lean-related results, emphasizing the previous six weeks. Queries included directed low-diameter decomposition, strong diameter, directed LDD, logarithmic loss, near-linear sampling, incident arcs and shortest paths. They found no equivalent sampler and do not establish priority.

The checker, its generated inputs and the diagram were created for this study. The paper sources use Typst with Libertinus Serif and New Computer Modern Math and static Pretendard for Korean. The PDFs embed font subsets. The source and checker directories contain no third-party program, paper, dataset or standalone font. See [Typst](https://github.com/typst/typst), [Libertinus](https://github.com/alerque/libertinus), [New Computer Modern](https://ctan.org/pkg/newcomputermodern) and [Pretendard](https://github.com/orioncactus/pretendard) for licenses.

Human expert review: None yet.

## 선행 연구

Bringmann, Cassis, Fischer의 FOCS 2023 논문 전체판 정리 5는 강한 지름을 보장하는 빠른 알고리즘에서 O(log³ n)의 손실을 얻었습니다. Bringmann, Fischer, Haeupler, Latypov의 ICALP 2025 논문은 작은 손실로도 강한 지름 분해가 존재한다고 밝혔습니다. 그 논문의 빠른 알고리즘은 약한 지름을 씁니다. arXiv, Hexagon, Zenodo, GitHub와 Lean 관련 자료를 검색했지만 이 손실과 강한 지름을 함께 보장하는 같은 준선형 시간 결과는 찾지 못했습니다. 빠진 문헌이 있을 수 있습니다.
