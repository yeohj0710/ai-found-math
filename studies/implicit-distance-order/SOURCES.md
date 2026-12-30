# Sources and scope

Sections 1 to 7 give a direct proof. No theorem from another paper is needed.

1. HyeongJun Yeo, [A Square-Root Log Barrier for Ordered Shortest-Path Recursion](https://github.com/yeohj0710/ai-found-math/tree/main/studies/ordered-shortest-paths). Public research study. Sections 2 to 5 motivate marking on trees and hiding the order of leaves. That result counts repeated visits. Here a single pointer per vertex describes the recursion. In particular we prove a matching bound on n plus the comparison count even without a height limit by making location choices on paths with fixed suffixes.
2. Ran Duan, Xiao Mao, Xinkai Shu and Longhui Yin, [A Faster Directed Single-Source Shortest Path Algorithm](https://doi.org/10.4230/LIPIcs.ICALP.2026.81). Peer-reviewed ICALP 2026 paper. The ordered returns motivate the question. No equivalence with a particular algorithm is asserted.
3. Bin Cai, [Beyond Distance Ordering: Resource Complexity and Universal Optimality of Exact Labeled Directed Shortest Paths](https://arxiv.org/abs/2609.04825v1). Preprint. Separates the resource question for labeled distances from the ordering problem.

Other comparisons included [sparse directed graphs](https://arxiv.org/abs/2611.26453v2), [fixed-depth bootstrapping](https://arxiv.org/abs/2611.36521v1) and the [C-HD proof repository](https://github.com/spicylemonade/c-hd-proof). The running time of the construction in this study assumes the tree and the real keys are supplied. It does not give an algorithm for recovering those inputs from a general graph.

## Files and licenses

The diagram code, mathematical text and finite checks were written for this study. The examples are generated locally. No separate paper, third-party dataset or executable is bundled. The bibliography is inline in Section 7 of each source. The overview SVG comes from overview.typ and diagram.typ.

The PDFs and SVG were built using the [Typst Python package 0.15.2](https://pypi.org/project/typst/0.15.2/) and its Typst 0.15.1 engine. These were build tools only. The PDFs embed subsets of [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) and [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE), both distributed under SIL OFL 1.1, and [New Computer Modern Math](https://ctan.org/pkg/newcomputermodern) under the GUST Font License. No standalone font file is included.

## 선행 연구

2026년 12월 29일까지 arXiv, Hexagon, Zenodo, GitHub와 Lean 저장소를 조사했습니다. 앞선 거리순 재귀 연구는 호출별로 반복한 방문을 셉니다. 이 연구에서는 마지막 호출의 위치만 기록합니다. 조사한 범위에서 이 조건의 같은 상한과 하한을 찾지 못했습니다. 이 조사만으로 우선권을 판단할 수 없습니다.
