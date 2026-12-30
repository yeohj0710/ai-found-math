# Sources and materials

## Prior work

- [Benjamini and Hochberg (1995)](https://doi.org/10.1111/j.2517-6161.1995.tb02031.x), journal article. Definition of the step-up procedure.
- [Dobriban (2026)](https://doi.org/10.1073/pnas.2626267123), journal article. A failure of FDR control with two-sided Gaussian tests and shared noise.
- [Meng (2026)](https://hexagonmath.org/pdf/2612.00070v1), public preprint, Table 1. Finite common-factor examples with a small number of identical alternatives.
- [Lei (2026)](https://arxiv.org/abs/2607.14812v4), public preprint. Formulation of the worst Gaussian inflation problem.
- [Su (2018)](https://arxiv.org/abs/1812.08965v1), public preprint version. FDR-linking and maxima involving the true nulls.
- [Wei (2026)](https://arxiv.org/abs/2611.40273v2), public preprint, Theorem 2.1. A uniform upper bound with arbitrary alternatives. At these levels and sizes the printed upper bounds here are smaller.
- [Meng (2026)](https://hexagonmath.org/pdf/2612.02723v1), public preprint, Theorems 1 and 2. A sharper uniform asymptotic bound with an unspecified constant in the remainder.

These references give context and do not supply any unproved estimate needed for the numerical theorem. This supplement makes no claim to the smallest example or the best possible bounds.

## Included assets

All data in bounds.csv are model parameters and outputs of the accompanying code. No third-party program or data file is distributed. The code calls NumPy (BSD 3-Clause). The PDFs embed subsets of New Computer Modern (GUST Font License) and the Korean edition also embeds Pretendard (SIL Open Font License 1.1). Use static Pretendard Regular, Medium, SemiBold and Bold, with Typst's bundled New Computer Modern fonts. From the paper directory run

```
typst compile --input lang=en paper.typ Gaussian-BH-Nominal-Levels-EN-HJ-Yeo.pdf
typst compile --input lang=ko paper.typ Gaussian-BH-Nominal-Levels-KO-HJ-Yeo.pdf
```

## 선행 연구

Dobriban과 Meng이 가우스 상관관계에서 거짓발견률이 목표치를 넘어서는 유한한 예를 제시했습니다. 이 보충 자료는 요청한 목표치와 검정 수에서 양쪽 범위를 계산합니다. 상한에는 구간별 최댓값의 기울기를, 하한에는 공통 요인을 고정했을 때의 순위 확률을 썼습니다. 최적성이나 선후 관계는 주장하지 않습니다.
