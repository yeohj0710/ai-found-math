# Sources and dependencies

The theorem and all the estimates used to prove it are established in Sections 1 to 7 of the paper. Section 8 contains the bibliography. The links below identify the context and the origin of the construction.

1. Edith Cohen, Eran Halperin, Haim Kaplan and Uri Zwick, [Reachability and Distance Queries via 2-Hop Labels](https://doi.org/10.1137/S0097539702403098), SIAM Journal on Computing 32 (2003), 1338–1355. Peer-reviewed. Definition 3.3 permits an arbitrary hub set with real entries. Each entry is usable as an arc in the two-hop network.
2. Adrian Kosowski, Przemysław Uznański and Laurent Viennot, [Hardness of Exact Distance Queries in Sparse Graphs Through Hub Labeling](https://doi.org/10.1145/3293611.3331625), peer-reviewed PODC 2019 paper. See the [author version](https://arxiv.org/abs/1902.07055v3). The coordinate layers and squared change cost originate here. We retain the reverse sweep and squared costs of that construction, change the cluster and length parameters, and add independent increments in the initial sweep. This supports a bound for arbitrary Steiner hubs and a matching construction on the same graph for more hops.
3. Sichen Wang, [The Value of Steiner Hubs in Two-Hop Distance Labeling](https://arxiv.org/abs/2611.01106v1), preprint. Section 1 explains the distinction between vertex and Steiner hubs. That paper studies products of metrics under an additional hypothesis on betweenness.
4. Greg Bodwin and Gary Hoppenworth, [Folklore Sampling is Optimal for Exact Hopsets: Confirming the Square Root of n Barrier](https://arxiv.org/abs/2304.02193v3), peer-reviewed FOCS 2023 paper, author version. This studies exact hopsets on the original vertex set.
5. Aaron Bernstein, Henry Fleischmann, Bernhard Haeupler, Gary Hoppenworth and Thatchaphol Saranurak, [Polynomial Lower Bounds for Steiner Shortcuts via Test Functions](https://arxiv.org/abs/2611.07043v1), preprint. Corollary 4.1 gives a polynomial hop lower bound at a low edge budget. Our family gives matching exponents with subpolynomial losses and resolves the edge exponent at each fixed hop count on that family. It does not establish a polynomial hop lower bound at a near-linear edge budget.

## Materials

All proof text, diagrams, test code and test data were prepared for this study. No third-party document, dataset or software binary is included. The overview figure is generated from overview.typ and diagram.typ. Both papers use layout.typ and diagram.typ.

The [Typst Python package 0.15.2](https://pypi.org/project/typst/0.15.2/) with Typst 0.15.1 was used for PDF and SVG output. Embedded font subsets use [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) and [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE), both SIL OFL 1.1, and [New Computer Modern Math](https://ctan.org/pkg/newcomputermodern), GUST Font License. No separate font files are supplied.

## 선행 연구

한국 시각 2026년 12월 30일까지 arXiv, Hexagon, Zenodo, GitHub와 Lean 저장소를 조사했습니다. 희소 그래프의 정점 라벨, 곱 거리 공간의 임의 경유지, 정확한 지름길 집합과 간선 수를 작게 제한한 슈타이너 지름길 집합에 대한 하한을 확인했습니다. 한 무가중 그래프족에서 모든 이동 횟수에 대해 이번과 같은 지수의 상한과 하한을 함께 주는 결과는 조사한 범위에서 찾지 못했습니다. 이 조사만으로 우선권을 판단할 수 없습니다.
