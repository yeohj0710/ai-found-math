# Sources and attribution

The bibliography in `paper/references.typ` gives the works cited in the article. All coefficients in this note refer to the ordinary Benjamini-Hochberg (BH) procedure. We checked the following public sources at the level indicated.

- Y. Benjamini and Y. Hochberg, [1995](https://doi.org/10.1111/j.2517-6161.1995.tb02031.x), introduced the procedure. Y. Benjamini and D. Yekutieli, [2001](https://doi.org/10.1214/aos/1013699998), gave the harmonic correction under unrestricted dependence.
- E. Dobriban, [arXiv:2607.12208v1](https://arxiv.org/abs/2607.12208v1), Theorem 1, is a fixed-level two-sided example. L. Lei, [arXiv:2607.14812v4](https://arxiv.org/abs/2607.14812v4), Theorems 2.1 and 3.1, Propositions 2.2 and 3.2, and Conjecture 1, gives the square-root-logarithmic lower bounds and formulates the question of their sharpness.
- Z. Wei, [arXiv:2611.40273v2](https://arxiv.org/abs/2611.40273v2), Theorems 2.1 and 2.2, 4.1, 4.4, 5.1 and Section 7. The model allowing arbitrary alternatives differs from joint Gaussian scores with fixed means.
- E. Hoxha, [Hexagon 2612.04743v1](https://hexagonmath.org/pdf/2612.04743v1), Theorem 1 and its proof, gives the logarithmic lower order with no restriction on dimension or covariance. The later [lower bound](https://hexagonmath.org/pdf/2612.04949v1) and [upper bound](https://hexagonmath.org/pdf/2612.04986v1) report coefficients 0.0990055 and 0.2495 on the scale q log(1/q). We use those statements for context only. We did not independently certify those two proofs. These identifiers belong to Hexagon.
- W. Meng, [Hexagon 2612.02723v1](https://hexagonmath.org/pdf/2612.02723v1), Theorems 1 and 2, treats centered Gaussian Simes tests and arbitrary alternatives. C. Lyu and R. Wang, [arXiv:2611.19589v1](https://arxiv.org/abs/2611.19589v1), and the [Gaussian BH repository](https://github.com/mrzhsz3210/gaussian-bh-research) also distinguish monotone alternatives from fixed Gaussian means. We checked the model assumptions when comparing results.

## Finite families

- The lower construction adapts Wei, Supplement S2.9, pp. 32-33. Its common Gaussian factor, noise in the nulls and signal profile (1+r)x_j-G are Wei's. The choice r=x_m/x_1, the number of signals, and the estimates through the endpoints here let log(m)/log(1/q) tend to zero. Wei's Theorem 4.4 fixes a positive exponent in a fixed-factor class. Our upper bound allows the entire correlation matrix to vary.
- The upper proof uses the [Gaussian polytope inequality](https://arxiv.org/abs/1711.10696v1), Theorem 1 of V. Chernozhukov, D. Chetverikov and K. Kato, and the standard Prékopa-Leindler inequality for Gaussian measure. The latter applies to sums of open sets, even when a rank condition is nonconvex.
- The order for unbounded dimension is prior work. The leading constant here requires growing m and log(m) = o(sqrt(log(1/q))). The order result includes log(m) = O(sqrt(log(1/q))). The proof leaves a gap for faster growth.

## Files and checks

All article text and check code in the package were prepared for this study. No third-party source files, datasets, executables or standalone font files are distributed. The PDFs use embedded font subsets from [Libertinus](https://github.com/alerque/libertinus) and [Pretendard](https://github.com/orioncactus/pretendard) (SIL Open Font License), with [New Computer Modern](https://ctan.org/pkg/newcomputermodern) for mathematics (the family lists the GUST Font License and GPL 3 with font exception). The Python check uses the standard library and generated inputs. The argument is analytic. The computation is an illustration and is unnecessary for validity. No Lean verification was performed. Human expert review: None yet.

# Further prior work

Added on 28 December 2026 after a second literature search.

- [arXiv:2611.32898](https://arxiv.org/abs/2611.32898) bounds the inflation when correlations decay with distance. The model here allows every correlation matrix.

# 선행 연구

하한에 쓴 신호 구성은 Wei의 연구에서 출발했습니다. 로그의 제곱근이 들어간 하한은 Lei와 Dobriban이 보였습니다. 검정 수에 제한이 없을 때의 차수 q log(1/q)는 Hoxha의 최근 초안에 있으며 우리가 확인하지는 않았습니다. 정해진 검정 수가 늘어날 때 모든 상관을 허용하고 상수까지 맞춘 앞선 결과는 찾지 못했습니다. 최초라고 주장하지 않습니다. 논문 제목과 정리 번호는 위의 영문 목록에 있습니다.
