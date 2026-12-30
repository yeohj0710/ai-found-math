# Sources and scope

The paper proves its assertions directly. It invokes no external mathematical theorem. The following are antecedents and comparisons.

1. HyeongJun Yeo, [A Square-Root Log Barrier for Ordered Shortest-Path Recursion](https://github.com/yeohj0710/ai-found-math/tree/main/studies/ordered-shortest-paths). Public research study. Sections 2 to 5 supply the starting hidden-order construction. The previous lower bound charges recurring visits by call. Here some short branches can stop, interval packing prevents counting an entrance repeatedly, and the numerical rules count different stored values even with unrestricted reuse.
2. Adrian Kosowski, Przemysław Uznański and Laurent Viennot, [Hardness of Exact Distance Queries in Sparse Graphs Through Hub Labeling](https://doi.org/10.1145/3293611.3331625). Peer-reviewed PODC 2019 paper. [arXiv:1902.07055v3](https://arxiv.org/abs/1902.07055v3). The layered coordinate grid with squared transition costs is their idea. Section 7 uses several full sweeps and divisible endpoints. A coefficient-vector argument handles arbitrary sums of stored registers.
3. Ran Duan, Xiao Mao, Xinkai Shu and Longhui Yin, [A Faster Directed Single-Source Shortest Path Algorithm](https://doi.org/10.4230/LIPIcs.ICALP.2026.81). Peer-reviewed ICALP 2026 paper. Algorithms 2 and 3 motivate the size, contact and ordered-return conditions. No claim of unconditional equivalence with a particular implementation.
4. Bin Cai, [Beyond Distance Ordering: Resource Complexity and Universal Optimality of Exact Labeled Directed Shortest Paths](https://arxiv.org/abs/2609.04825v1). Preprint. The resource question there concerns final labeled distances.
5. Valery (Binyamin) Grishin and Aryeh Lev Zabokritskiy (Yohananov), [Improved Bounds for Directed SSSP in Sparse and Intermediate-Density Graphs](https://arxiv.org/abs/2611.26453v2). Preprint. General sparse directed upper bound.
6. Jerry Yao-Chieh Hu and Zhao Song, [Fixed-Depth Bootstrapping for Directed Shortest Paths](https://arxiv.org/abs/2611.36521v1). Preprint. General sparse directed upper bound.

Related cases examined included [sparse supports with few DFS exceptions](https://arxiv.org/abs/2611.29660v1), [few short cycles](https://github.com/yeohj0710/ai-found-math/tree/main/studies/few-short-cycles), and [integer lengths after preprocessing](https://hexagonmath.org/2612.04478v2). The numerical lower bounds concern the rules stated in the paper. They place no such restriction on algorithms producing only the final distances.

## Files and licenses

The diagram code, mathematical text and finite checks were written for this study. The examples are generated locally. No separate paper, third-party dataset or executable is bundled. The bibliography is inline in Section 8 of each source. The overview SVG comes from overview.typ and diagram.typ.

The PDFs and SVG were built using the [Typst Python package 0.15.2](https://pypi.org/project/typst/0.15.2/) and its Typst 0.15.1 engine. These were build tools only. The PDFs embed subsets of [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) and [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE), both distributed under SIL OFL 1.1, and [New Computer Modern Math](https://ctan.org/pkg/newcomputermodern) under the GUST Font License. No standalone font file is included.

## 선행 연구

2026년 12월 29일까지 arXiv, Hexagon, Zenodo, GitHub와 Lean 저장소를 확인했습니다. 앞선 거리순 재귀 하한은 호출별로 같은 방문을 다시 셉니다. 이번 하한은 서로 다른 계산값을 세며 짧은 곁가지도 먼저 빠질 수 있습니다. 조사한 범위에서 같은 조건의 하한을 찾지 못했습니다. 이 조사만으로 우선권을 판단할 수 없습니다.
