# Sources and credits

## Directed shortest paths

1. Ran Duan, Jiayi Mao, Xiao Mao, Xinkai Shu and Longhui Yin. [Breaking the Sorting Barrier for Directed Single-Source Shortest Paths](https://doi.org/10.1145/3717823.3718179). STOC 2025. The algorithm and result numbers in the paper follow [arXiv:2504.17033v2](https://arxiv.org/abs/2504.17033v2). Algorithms 1 to 3, Lemmas 3.7 and 3.12, and Remark 3.8 supply the pivot, ordering and depth rules. Line 14 of Algorithm 3 gives the explicit scan of child returns.
2. Ran Duan, Xiao Mao, Xinkai Shu and Longhui Yin. [A Faster Directed Single-Source Shortest Path Algorithm](https://doi.org/10.4230/LIPIcs.ICALP.2026.81). ICALP 2026. The discussion uses the proceedings numbering, in particular Section 2.4, Section 3.4, Algorithms 1 to 4, Observation 2, Remark 5 and Lemmas 3, 9 and 12. The supporting trees in Remark 5 matter for the fresh search charge. The corresponding complete return specification in [arXiv:2602.07868v2](https://arxiv.org/abs/2602.07868v2) is in Lemma 3.7.
3. Valery (Binyamin) Grishin and Aryeh Lev Zabokritskiy (Yohananov). [Improved Bounds for Directed SSSP in Sparse and Intermediate-Density Graphs](https://arxiv.org/abs/2611.26453v2). Algorithms 1 and 2, Sections 4.3 and 5.2, Theorem 4.1, equations (29), (31), (42), Lemma 8.1 and Appendix D specify the outer recursion and its retained targets. Conditions (I1), (I2), (F′) and Lemma 4.2 control labels of retained vertices outside the target.
4. Jerry Yao-Chieh Hu and Zhao Song. [Fixed-Depth Bootstrapping for Directed Shortest Paths](https://arxiv.org/abs/2611.36521v1). Definition 3.9, Lemmas 3.11 to 3.13 and 3.21, Algorithms 8 to 10 and Theorem 3.32 describe the outer recursion, exhaustion rule and returned bands.
5. Nikolai Khobotov. [An Implementation and Audit of the Duan–Mao–Shu–Yin Directed Shortest-Path Algorithm](https://doi.org/10.5281/zenodo.21478494). Zenodo, 2026. This record addresses the distinction between a stated return guarantee and the base-case pseudocode.
6. Valery (Binyamin) Grishin and Aryeh Lev Zabokritskiy (Yohananov). [Faster Directed SSSP on Digraphs with Random Sparse Supports or Few DFS Exceptions](https://arxiv.org/abs/2611.29660v1). Theorems 1.1 and 3.1 give the random-support and disjoint-short-cycle guarantees discussed in Section 7.
7. Bin Cai. [Beyond Distance Ordering: Resource Complexity and Universal Optimality of Exact Labeled Directed Shortest Paths](https://arxiv.org/abs/2609.04825v1). Theorems 5.2 and 6.1 concern the number of comparisons at restricted addition budgets.
8. Bin Cai. [Uniform Guarded Bootstrapping for Topology-Sensitive Directed Shortest Paths](https://arxiv.org/abs/2611.34600v1). Theorem 1.1 uses an optimal joint comparison and addition cost on a fixed topology.

The lower bounds concern executions satisfying the specified conditions. The references supply algorithm definitions and stated guarantees. The proof of the main theorem uses no running-time estimate from them.

## Files and fonts

The diagrams, their drawing code, the finite examples and their checks are original to this study. The data are small deterministic outputs of the supplied programs. No third-party paper, code library or external dataset is bundled. The PDF and SVG builds used the [Typst Python package](https://pypi.org/project/typst/0.15.2/). Typst is a build tool.

- The Korean PDF embeds static subsets of [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) by Kil Hyung-jin, under the SIL Open Font License 1.1.
- The English body and diagrams use [Libertinus Serif](https://github.com/alerque/libertinus/blob/master/OFL.txt) from the Libertinus Project, under the SIL Open Font License 1.1.
- The mathematical typesetting uses [New Computer Modern Math](https://ctan.org/pkg/newcomputermodern), distributed under the GUST Font License.

The source files refer to fonts by name. No standalone font files are included.

# 선행 연구

여기서 다루는 재귀는 Duan 등과 그 뒤 연구자들의 최근 알고리즘에서 왔고 출처에 적었습니다. Haeupler 등은 정점을 거리순으로 나열해 출력해야 할 때의 하한을 증명했는데, 요구 조건이 다릅니다. 이 재귀에 관한 하한은 조사한 문헌에서 찾지 못했습니다. 조사만으로 우선권을 판단할 수는 없습니다. 논문 제목과 정리 번호는 위의 영문 목록에 있습니다.
