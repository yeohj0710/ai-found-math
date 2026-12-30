# Sources and scope

The paper proves all mathematical estimates it uses. No result from a preprint is assumed.

- Benjamini and Hochberg (1995), [Controlling the false discovery rate](https://doi.org/10.1111/j.2517-6161.1995.tb02031.x). Peer-reviewed journal article. Step-up testing.
- Storey, Taylor and Siegmund (2004), [Strong control, conservative point estimation and simultaneous conservative consistency of false discovery rates](https://doi.org/10.1111/j.1467-9868.2004.00439.x). Peer-reviewed journal article. Adaptive testing.
- Blanchard and Roquain (2009), [Adaptive false discovery rate control under independence and dependence](https://www.jmlr.org/papers/v10/blanchard09a.html), Proposition 17. Peer-reviewed journal article. The identical-uniform rejection probability is min(λ, qm(1−λ)). This follows directly from (1) because with a common p-value at most λ the denominator is one.
- Heesen and Janssen, [arXiv:1410.8290](https://arxiv.org/abs/1410.8290), (6.2) and (6.5). Preprint version consulted for the capped procedure and additive correction.
- Zijian Wei, [arXiv:2611.40273v2](https://arxiv.org/abs/2611.40273v2), Section 3. Preprint. Gaussian sections and crossing inequalities.
- W. Meng, [Hexagon 2612.02723v1](https://hexagonmath.org/pdf/2612.02723v1), Sections 2 to 4. Preprint. The small-level Gaussian Simes bound and enlargement and pair arguments. Sections 2 and 3 give a self-contained version and additional translations for the localized estimate (5).

Searches on 29 December 2026 covered arXiv, Hexagon, the web, Zenodo, GitHub and Lean repositories using terms including Gaussian dependence, Benjamini-Hochberg, adaptive, Simes, Storey, global null, worst case, excess and leading constant. The searches may miss unindexed or differently titled work. The English proof was reviewed by two separate AI readers before typesetting and before Section 8 was added. Human expert review is pending.

## Materials and build

The numerical data are produced by the included code. There are no third-party datasets or figures. The PDFs embed font subsets of New Computer Modern (GUST Font License) and Pretendard (SIL Open Font License 1.1). No font files are separately redistributed. With Typst and those fonts installed, including static Korean weights 400, 500, 600 and 700, run these commands in the paper directory.

```sh
typst compile --input lang=en paper.typ Gaussian-Storey-Global-EN-HJ-Yeo.pdf
typst compile --input lang=ko paper.typ Gaussian-Storey-Global-KO-HJ-Yeo.pdf
```

## 선행 연구

동일한 균등 p값을 써서 λ에 이르는 예는 Blanchard와 Roquain이 보였습니다. Simes 부등식의 증명은 Wei와 Meng의 방법을 발전시켰습니다. 여기서는 모든 고정된 기준값에서 극한계수를 구하고 가우스 관측값 하나를 유계 구간에 제한한 부등식을 증명했습니다. 검색한 범위에서는 같은 계수를 구한 선행 결과를 찾지 못했습니다. 검색에 잡히지 않은 연구가 있을 수 있습니다.
