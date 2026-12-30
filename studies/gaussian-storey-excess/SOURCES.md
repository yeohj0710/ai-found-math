# Sources and scope

## Procedures

- Benjamini and Hochberg (1995), [Controlling the false discovery rate](https://doi.org/10.1111/j.2517-6161.1995.tb02031.x). Peer-reviewed journal article. Ordinary step-up testing.
- Storey, Taylor and Siegmund (2004), [Strong control, conservative point estimation and simultaneous conservative consistency of false discovery rates](https://doi.org/10.1111/j.1467-9868.2004.00439.x). Peer-reviewed journal article. Adaptive testing.
- Blanchard and Roquain (2009), [Adaptive false discovery rate control under independence and dependence](https://www.jmlr.org/papers/v10/blanchard09a.html), Proposition 17. Peer-reviewed journal article. The value min(λ, qm(1−λ)) there is for the BR-1S procedure. The separately named Storey procedure has an additional term. For (2) the same value follows directly.
- Heesen and Janssen, [arXiv:1410.8290](https://arxiv.org/abs/1410.8290), (6.2) and (6.5). Public preprint version consulted for the capped estimator with the additive correction. Equation (2) specifies the rule used here.

## Ordinary BH bounds

- Zijian Wei, [arXiv:2611.40273v2](https://arxiv.org/abs/2611.40273v2), Section 3. Public preprint. Section 2 of our paper adapts the integrated-exceedance argument and supplies the convex-section proof.
- Erdit Hoxha, [Hexagon 2612.04743v1](https://hexagonmath.org/pdf/2612.04743v1), Lemma 2 and the construction for the ordinary BH lower bound. Public preprint. Sections 5 through 7 use the cycle statistics and finite Gaussian alternatives, with an offset grid and a common interval of levels.

All estimates used to prove the orders are derived in the text. The papers above are credited for the procedures, benchmarks and methods. No theorem from a preprint is assumed. Searches on 29 December 2026 covered recent arXiv and Hexagon records, the web, GitHub including Lean, and Zenodo, with terms including Gaussian dependence, false discovery rate, Benjamini-Hochberg, Storey, global null, worst case and excess. The search may miss unindexed work.

## Reproduction and materials

The data table comes from `code/check.py`. The source and code contain no third-party datasets or illustrations. The PDF files embed font subsets of New Computer Modern (GUST Font License) and Pretendard (SIL Open Font License 1.1). No font installers or font binaries are distributed separately. For rebuilding, install the fonts, including static Korean faces at weights 400, 500, 600 and 700. In the paper folder run

```sh
typst compile --input lang=en paper.typ Gaussian-Storey-Excess-EN-HJ-Yeo.pdf
typst compile --input lang=ko paper.typ Gaussian-Storey-Excess-KO-HJ-Yeo.pdf
```

The independent proof readers looked at the English mathematical proof before typesetting. The Korean text and the finite illustration were added afterward. Human expert review is pending.

## 선행 연구

같은 p값만으로 λ에 이르는 예는 Blanchard와 Roquain이 보였습니다. 일반 가우스 BH의 차수는 Wei와 Hoxha가 보고했습니다. 여기서는 일반 BH에서 목표치를 바꿔도 유지되는 하한을 구성하고 Storey 방식에서 λ를 넘어서는 폭을 두 경우로 나눠 상한과 하한의 차수를 맞췄습니다. 검색한 범위에서 이 두 차수를 구한 선행 연구는 찾지 못했습니다. 선후 관계를 단정하지 않습니다.
