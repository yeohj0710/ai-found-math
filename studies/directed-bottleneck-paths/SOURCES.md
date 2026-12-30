# Sources and scope

The running-time proof is self-contained. No outside theorem is needed as a black box.

## All destinations

- Ran Duan, Kaifeng Lyu and Yuanhang Xie, [Single-Source Bottleneck Path Algorithm Faster than Sorting for Sparse Graphs](https://doi.org/10.4230/LIPIcs.ICALP.2018.43), ICALP 2018, peer reviewed. The improved four-author version below is the comparison used here.
- Ran Duan, Kaifeng Lyu, Hongxun Wu and Yuanhang Xie, [Single-Source Bottleneck Path Algorithm Faster than Sorting for Sparse Graphs](https://arxiv.org/abs/1808.10658v1), preprint, 2018. Theorem 10 and Remark 4.2 give the high-probability and expected bounds for their Las Vegas algorithm.
- Uri Zwick, [Linear and almost linear deterministic and randomized algorithms for the directed bottleneck path problem and for deterministic graphical games](https://hexagonmath.org/2612.03391v1), Hexagon preprint 2612.03391v1, 17 December 2026. Page 2 announces, with proofs deferred, the deterministic square-root-logarithm bound for the single-source problem. The expected linear result concerns a single designated destination.

## Methods and attribution

- HyeongJun Yeo, College of Pharmacy, Yonsei University, [Directed shortest paths with few short undirected cycles](https://github.com/yeohj0710/ai-found-math/blob/main/studies/few-short-cycles/README.md), public AI-generated preprint, 28 December 2026, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proof adapts Sections 2 to 7 and Appendices B and C on grouped forests, suspension, restoration and transfers. Changes include a full induced graph on current groups, group membership frozen during growth, simultaneous removal and reverse minimax recovery, and deferred queue insertions for unbounded batches. The figure and test programs were made for the present paper.
- Ran Duan, Jiayi Mao, Xiao Mao, Xinkai Shu and Longhui Yin, [Breaking the Sorting Barrier for Directed Single-Source Shortest Paths](https://arxiv.org/abs/2504.17033v2), STOC 2025, peer reviewed, authors’ version linked. Background on recursive prefixes.
- Ran Duan, Xiao Mao, Xinkai Shu and Longhui Yin, [A Faster Directed Single-Source Shortest Path Algorithm](https://doi.org/10.4230/LIPIcs.ICALP.2026.81), ICALP 2026, peer reviewed. Background on grouped additive shortest paths.

## Files

The bilingual papers use Typst. Their bibliography is inside each main source. The overview uses the same diagram as the papers. The PDF files include font subsets. [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) and [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) use the SIL Open Font License 1.1. [New Computer Modern Math](https://ctan.org/pkg/newcomputermodern) uses the GUST Font License. No external graph data, software binaries, font files or third-party illustrations are distributed as separate files. The numerical checks use only the Python standard library.

## 선행 연구

한국 시각 2026년 12월 30일까지 arXiv, Hexagon, Zenodo, GitHub와 Lean 저장소를 조사했습니다. 모든 도착점을 다룬 Duan 등 네 명의 2018년 판은 무작위 알고리즘으로, Zwick의 2026년 12월 심사 전 논문은 결정적 알고리즘으로 로그 지수 1/2을 제시했습니다. Zwick의 논문은 이 결과를 예고하고 증명은 뒤로 미뤘습니다. 확인한 문헌에서는 같은 계산 모형에서 이보다 작은 지수로 모든 도착점을 처리한 결과를 찾지 못했습니다. 이 조사만으로 우선권을 판단할 수 없습니다.
