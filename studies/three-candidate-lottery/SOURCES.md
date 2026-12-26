# Prior work and materials

## Unrestricted lotteries

Moses Charikar and Prasanna Ramakrishnan, [Metric Distortion Bounds for Randomized Social Choice](https://doi.org/10.1137/1.9781611977073.116), SODA 2022, 2986–3004, determined the three-candidate optimum for arbitrary probabilities. The [author’s publication list](https://pras1712.github.io/papers.html) links to [arXiv:2111.03694](https://arxiv.org/abs/2111.03694). The references to sections and pages below use [version 1](https://arxiv.org/pdf/2111.03694v1).

- Section 4, equation (3) and Table 1 give the hard election. With $m=3$ their parameter $k=m-3$ is zero. Our $K$ counts the equal entries in a list. Section 3 of our paper recovers the shares of $132,231,321$ by minimizing a rational function. The unique root of a sextic in $(0,1)$ specifies the shares exactly.
- Section 5.1, Propositions 3 and 4 and Lemma 5 reduce the distance constraints to six inequalities. Our variable $q$ is twice their unnormalized variable. We prove the six-row characterization directly, retaining comparisons at zero cost. Section 5.2, Lemma 6 supplies the deletion argument for tightness.
- Section 5.3 minimizes the objective in comparison coordinates. Our proof fixes $M^{-T}\mathbf1$ and decomposes a profile into profiles with at most three rankings. This identifies all equality cases and controls sequences approaching the supremum. Section 10 gives feasible decreasing directions at two stationary points discussed on pages 15 and 16 of the arXiv version. The unrestricted optimum and extremal construction remain unchanged.

## Uniform lists and support size

- Ziyi Cai, D. D. Gao, Prasanna Ramakrishnan and Kangning Wang, [Distortion of Metric Voting with Bounded Randomness](https://arxiv.org/pdf/2602.08871v2), give a constant-size list beating distortion three by an absolute constant. The number of candidates is unrestricted.
- Jianhao Jia and Bo Peng, [Robust Lottery Compression for Metric Voting](https://arxiv.org/pdf/2608.26854v1), Theorems 1.1 and 4.4, obtain $5/2+3(\pi/(8K))^{1/3}+2\sqrt{\pi/(8K)}$ for $K\ge802$. Their compression result gives $\rho+(H+1)\sqrt{\pi/(8K)}$ for a lottery of distortion at most $\rho$ when each supported candidate has individual distortion at most $H$.
- Yitao Zheng, [Metric distortion of uniform voting lists and distinct committees](https://doi.org/10.5281/zenodo.25117691), Theorem 1 and Corollary 4, give a list of length $K$ with distortion at most $\rho+60(\rho+9)/\sqrt K$ for any lottery of finite distortion at most $\rho$. The guarantee is independent of the numbers of candidates and voters. The distinct-committee objective in that paper is separate from the single-winner question.
- Gueorgui Maissouradze, [Lower bounds for the metric distortion of short lotteries](https://github.com/PatatePatatePatate/two-candidate-distortion/blob/3a1b1f77b1dcc6555a78fe4c9b649c81f8cee07b/paper/main.tex), 23 December 2026, uses $K+1$ candidate groups to obtain $2+(3K+2)/(2K(K+1))$ for even $K$ and $2+(3K+1)/(2K(K+1))$ for odd $K$. In our result $K+1$ is a probability denominator and there are always three candidates. The [Lean statements](https://github.com/PatatePatatePatate/two-candidate-distortion/blob/3a1b1f77b1dcc6555a78fe4c9b649c81f8cee07b/lean/TwoCandidateDistortion.lean#L544-L605) concern arbitrary lotteries supported on at most two candidates in elections that may have more candidates. The uniform-list bound is separate.

An AI search through 26 December 2026 covered arXiv, author pages, Zenodo, GitHub and Lean repositories including [SocialChoiceLean](https://github.com/DominikPeters/SocialChoiceLean) and [stable lotteries](https://github.com/YQL-Skorpion/stable-lotteries). It found no earlier result giving the same leading coefficient or the second-order interval for three available candidates. The search can miss work and does not establish priority. We inspected the relevant formal statements without building those projects.

## 선행 연구와 검토 범위

Charikar와 Ramakrishnan은 후보 3명의 당선 확률을 자유롭게 정할 때의 최적값과 최악 사례를 구했습니다. 이번 논문은 두 저자의 순위 구성을 출발점으로 삼아 정확한 값을 6차식의 근으로 표시합니다. 가중치를 고정해서 순위표를 분해하면 등호가 성립하는 경우를 모두 찾고 최악점에 접근하는 수열도 다룰 수 있습니다. 10절은 arXiv판 5.3절의 두 정지점에서 값을 낮추는 방향을 제시합니다. 두 저자가 구한 세 후보 최적값과 최악 사례는 그대로 유지됩니다.

Cai 등은 상수 길이의 명단으로 왜곡률 3을 밑도는 방법을 제시했습니다. Jia와 Peng, Zheng은 후보 수에 제한이 없을 때의 근사 상계를 구했습니다. Maissouradze의 하계 구성에는 후보 집단이 $K+1$개 필요합니다. 여기서는 후보를 3명으로 고정하며 $K+1$은 최적 확률을 근사하는 격자의 분모입니다. 2026년 12월 26일까지 위 자료와 공개 저장소에서 같은 일차 계수나 이차 오차 구간을 제시한 결과를 찾지 못했습니다. 이 조사만으로 선취권을 판단할 수 없습니다.

## Files and attribution

The papers, illustration, verification code and expected output were prepared for this study. No third-party papers, datasets, font files or software packages are included as separate files. The PDFs embed subsets of [Latin Modern](https://ctan.org/pkg/lm) under the GUST Font License and [AMS fonts](https://ctan.org/pkg/amsfonts), including Computer Modern, under the SIL Open Font License. The Korean PDF also embeds subsets of [Pretendard](https://github.com/orioncactus/pretendard/blob/main/LICENSE) under the SIL Open Font License 1.1. The verification program uses [SymPy](https://www.sympy.org/) as an external dependency.

[The illustration](figure.svg) shows the triangle from Section 9 in coordinates in which $Q$ is squared Euclidean distance. Three lattice points are equally close to the orange circumcenter. Half the squared radius, in the units of $Q$, is the endpoint $\Gamma$.

[개요 그림](figure.svg)은 9절의 삼각형을 $Q$가 유클리드 제곱거리가 되도록 좌표를 바꿔 나타냅니다. 주황색 외심에서 가장 가까운 세 격자점까지의 거리는 같습니다. $Q$의 단위로 계산한 반지름의 제곱을 2로 나누면 이차 오차의 상극한 $\Gamma$를 얻습니다.
