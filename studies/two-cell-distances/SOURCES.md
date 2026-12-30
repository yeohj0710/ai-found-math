# Sources and scope

All arguments used to prove the three results are included in the paper.

1. Adrian Kosowski, Przemysław Uznański and Laurent Viennot, [Hardness of Exact Distance Queries in Sparse Graphs Through Hub Labeling](https://doi.org/10.1145/3293611.3331625). Peer-reviewed PODC 2019 paper. See also [the authors' manuscript](https://arxiv.org/abs/1902.07055v3). We use the idea of changing integer coordinates successively with a squared cost. Three independently variable split edges along each optimum give rows with a restriction on coordinate pairs. The small-ball argument applies to unrelated stored vectors.
2. Sichen Wang, [The Value of Steiner Hubs in Two-Hop Distance Labeling](https://arxiv.org/abs/2611.01106v1). Preprint. Relevant distinction between hubs at vertices and arbitrary Steiner hubs. Its product-metric question has extra structure not addressed here.
3. HyeongJun Yeo, [A Square-Root Log Barrier for Ordered Shortest-Path Recursion](https://github.com/yeohj0710/ai-found-math/tree/main/studies/ordered-shortest-paths). Public research study. The aligned leaves and the interrogation of an ordered hierarchy are related to Sections 2 to 5. Here one can share every real cell across every call. The proof uses different port choices at different left boundaries and charges triples of marked edges across all grid copies.
4. Arthur Sard, [The measure of the critical values of differentiable maps](https://doi.org/10.1090/S0002-9904-1942-07811-6), Bulletin of the American Mathematical Society 48 (1942), 883–890. Journal article. The smooth scalar case needed for the derivative reduction is proved in Section 2. For integer lengths the paper gives a different proof using bounded-size polynomial systems, specialization and a finite grid.

The search included work on [pivot-based distance oracles](https://arxiv.org/abs/2610.29624v3) and [approximate distance labeling in sparse graphs](https://arxiv.org/abs/2611.02821v1), both preprints. Our restrictions concern the final two real inputs to a selected decoder. They do not limit address selection or require two memory accesses for the entire query. The output condition also differs from returning a bit string with arbitrary digit access.

## Files and licenses

All figures, explanatory text, proofs and tests were prepared for this study. No third-party data, papers or software binaries are bundled. Section 12 contains the bibliography. The source of the overview is overview.typ with diagram.typ.

The [Typst Python package 0.15.2](https://pypi.org/project/typst/0.15.2/) and its Typst 0.15.1 engine were used to build the PDFs and SVG. The PDFs embed subsets of [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) and [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE), both under SIL OFL 1.1, and [New Computer Modern Math](https://ctan.org/pkg/newcomputermodern) under the GUST Font License. No standalone font file is included.

## 선행 연구

한국 시각 2026년 12월 30일까지 arXiv, Hexagon, Zenodo, GitHub와 Lean 저장소를 조사했습니다. 희소 그래프의 정점 경유지, 곱 거리 공간의 외부 경유지, 기준점을 쓰는 거리 자료구조에 관한 연구를 확인했습니다. 차수가 유계인 그래프에서 저장 방법을 제한하지 않고 두 칸을 쓰는 이번 하한과 같은 결과는 조사한 범위에서 찾지 못했습니다. 이 조사만으로 우선권을 판단할 수 없습니다.
