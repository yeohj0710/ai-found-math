# Sources for the three-offer guarantee

## Prior work

The comparison concerns the best permutation fixed before any observations, with independent nonnegative offers of known laws and at most one acceptance. Dates and version numbers refer to the sources consulted on 26 December 2026.

- [Agrawal, Sethuraman and Zhang, *On Optimal Ordering in the Optimal Stopping Problem*, v2](https://arxiv.org/abs/1911.05096v2). Definition 2.2 and Theorem 3 cover arbitrary numbers of offers with at most two values each. Example 1 provides the sharpness construction behind the two-offer example.
- [Anonymous, *The Sharp Free-Order Prophet Inequality*, Evidence Press, 0.1.0-candidate](https://evidencepress.org/releases/sharp-free-order-prophet/), [Zenodo record](https://doi.org/10.5281/zenodo.25213190), [source of Sections 7.1 and 7.2](https://github.com/ipitchford/sharp-free-order-prophet/blob/main/paper/horizon.tex). Section 7.1 gives the two-offer example in the form used here. Adding an identically zero offer gives an upper bound on the worst-case ratio. Section 7.2 asks whether the ratio can fall below four fifths with three offers.
- [Dongchen Li, *The Sharp Order-Selection Prophet Inequality*, v2](https://arxiv.org/abs/2612.23684v2). Theorem 6 gives the exact ratio for two unrestricted variables and a different value for two identically distributed variables.
- [Bo Peng and Zhihao Gavin Tang, *Order-Selection Prophet Inequality Goes i.i.d.*, v2](https://arxiv.org/abs/2610.34892v2) and [Navneel Singhal, *The Sharp Free-Order Prophet Inequality*, v2](https://arxiv.org/abs/2612.26700v2). The uniform guarantee over all horizons and the correction in Singhal's Theorem 1 do not imply the sharp fixed-horizon result here.
- [Dongchen Li, *Sharp 1/n Convergence Rates in Prophet Inequalities*, v1](https://arxiv.org/abs/2612.28096v1). Table 1 and Corollary 1.2 concern the distinction between two offers and convergence as the number of offers grows.

The [Evidence Press comparison statement](https://github.com/ipitchford/sharp-free-order-prophet/blob/main/enclose/Comparison.lean) and [its assurance notes](https://github.com/ipitchford/sharp-free-order-prophet/blob/main/ASSURANCE.md) concern a bound uniform in the number of offers. Li's [supporting files](https://arxiv.org/src/2612.23684v2) include a two-offer statement in Lean. These files were consulted for scope. The three-offer proof here has its own Lean proof (folder lean), written later and without these files. It has no human expert review. No priority claim is made.

## Materials

The bilingual text, diagram and three main Python programs were prepared for this study. The two programs in `code/review` are the independent checks written by Claude Opus 5.6. They use SymPy, NumPy and SciPy where indicated in [the instructions](code/README.md). No external datasets, copied paper figures, third-party packages or font files are distributed with the source.

The Korean PDF embeds subsets of [Pretendard](https://github.com/orioncactus/pretendard) under the SIL Open Font License 1.1. The papers use standard TeX fonts for Latin text and mathematics. References are included in each TeX file. The study text and figure are available under CC BY 4.0 and the code under MIT, as specified in the repository.
