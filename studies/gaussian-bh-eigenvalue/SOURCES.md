# Sources for the eigenvalue result

- Lihua Lei, [How Much Can Gaussian Dependence Inflate the Benjamini-Hochberg Procedure’s FDR?](https://arxiv.org/pdf/2607.14812v4), arXiv:2607.14812v4. Theorems 2.1 and 3.1 and Propositions 2.2 and 3.2 give lower bounds and their leading constants. Conjecture 1 concerns the unrestricted problem.
- Zijian Wei, [Uniform FDR consistency of the Benjamini-Hochberg procedure under Gaussian dependence](https://arxiv.org/pdf/2611.40273v2), arXiv:2611.40273v2. Theorem 4.1 gives the equivalent with a fixed number of factors. Proposition 4.5 treats small pairwise correlations and a common signal mean. Theorem 5.1 and Section 7 describe the eigenvalue problem with and without a signal budget. The present result removes the budget in the stated eigenvalue regime.
- Erdit Hoxha, [The worst-case false discovery rate of the Gaussian Benjamini-Hochberg procedure](https://hexagonmath.org/pdf/2612.04743v1), Hexagon 2612.04743v1. Theorem 1 supplies context for the unrestricted problem. None of the proofs in this study depend on that construction.
- Christer Borell, [The Ehrhard inequality](https://numdam.org/item/10.1016/j.crma.2003.09.031.pdf), C. R. Acad. Sci. Paris, Ser. I 337 (2003), 663–666. Theorem 1.1 is the external Gaussian inequality used in Section 4.

## Materials

The figure, paper source, test inputs and code were written for this study. The bibliography is in Section 12 of the paper and in its Typst source. The root SVG and the copy in the paper folder are identical. No source PDFs, external datasets, font files or executables are distributed as separate assets.

The PDFs embed subsets of [New Computer Modern](https://ctan.org/pkg/newcomputermodern) (the project lists the GUST Font License and GPLv3 with font exceptions by face) and, for Korean, [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) (SIL Open Font License 1.1).

# Further prior work

Added on 28 December 2026 after a second literature search.

- D. Ghosh and S. K. Sarkar, [arXiv:2608.21267v2](https://arxiv.org/abs/2608.21267v2), Theorem 3.1, bound the false discovery rate of BH through conditional variances for one given covariance matrix. Their upper bound grows with the number of tests. The bound here is uniform in that number and asymptotic in q.

# 선행 연구

Wei는 공통 요인 수를 고정했을 때의 정확한 최댓값을 증명했고, 논문 7절에서 최소 고윳값에 하한이 있고 신호 수에 제한이 없으면 어떻게 되는지 물었습니다. 이 연구는 그 물음에 같은 상수로 답합니다. 앞선 답은 조사에서 찾지 못했습니다. 최초라고 주장하지 않습니다. 논문 제목과 정리 번호는 위의 영문 목록에 있습니다.
