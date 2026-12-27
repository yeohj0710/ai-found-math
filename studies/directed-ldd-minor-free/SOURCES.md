# Sources and scope

The articles below are credited in both papers. The references give a source for each prior result used or compared. No paper text, data set, font file or third-party graphic is redistributed as a source file.

## Prior results

1. Bringmann, Fischer, Haeupler and Latypov, [Near-Optimal Directed Low-Diameter Decompositions](https://arxiv.org/abs/2502.05687v1). Definition 1.1 and Theorem 2.1 give the directed problem and the general upper bound. Lemmas 2.2, 2.5 and 2.6 inform the pricing, entropy and expansion argument in Sections 7 and 8.
2. Li, Mowry and Rao, [Faster Negative-Weight Shortest Paths and Directed Low-Diameter Decompositions](https://arxiv.org/abs/2510.22721v1). Theorem 2.1 gives the general loss with a faster sampler.
3. An and Filtser, [Directed Low Diameter Decomposition for Structured Digraphs](https://arxiv.org/abs/2606.31560v1). Definitions 1 and 2, Theorem 1 and the related-work discussion distinguish directed LDDs from quasipartitions and discuss pathwidth, treewidth and planar graphs.
4. Kawarabayashi and Sidiropoulos, [Embeddings of Planar Quasimetrics into Directed ℓ1 and Polylogarithmic Approximation for Directed Sparsest-Cut](https://arxiv.org/abs/2111.07974v1). Theorem 1.4 gives the planar quasipartition bound.
5. Chekuri and Jain, [Node-Weighted Multicut in Planar Digraphs](https://arxiv.org/abs/2601.20038v1). Lemma 3.7 and Corollary 3.8 state the rooted three-path separator used for comparison.
6. Dujmović, Morin and Wood, [Layered Separators in Minor-Closed Graph Classes with Applications](https://arxiv.org/abs/1306.1595v9). The structural input is the graph minor structure theorem of Robertson and Seymour in the form of Theorem 19 there, with the decomposition and vortex definitions in Sections 2 and 5. The dual-tree and vortex arguments adapt their proofs of the surface and almost-embeddable cases. The quoted structural theorem is used as an input.
7. Abraham and Gavoille, [Object Location Using Path Separators](https://dept-info.labri.fr/~gavoille/article/AG06a.pdf), research report RR-1394-06. Definition 1 and Theorem 1 give the shortest-path separator background.
8. Włodarczyk, [Polylogarithmic Shortest Path Decompositions for Minor-free Graphs in Near-linear Time](https://arxiv.org/abs/2612.36862v1). The discussion after Theorem 1 and Theorem 41 give context on selecting paths in supplied spanning trees. The paper here makes a polynomial running-time claim for general excluded minors.

## Files and reproduction

The two Typst sources import the local files `typeset.typ`, `references.typ` and `bridge.typ`. The last draws Figure 1 directly. The separate SVG is an export of this original drawing. The code directory contains the finite checks and their instructions. The proofs do not rely on the checks.

The PDFs were produced with the Typst 0.15.1 engine via the Python package typst 0.15.2. The sources use the bundled Libertinus Serif and New Computer Modern Math, plus Liberation Sans and the static Pretendard family. [Liberation Sans](https://github.com/liberationfonts/liberation-fonts), [Pretendard](https://github.com/orioncactus/pretendard) and [Libertinus Serif](https://github.com/alerque/libertinus) use the SIL Open Font License 1.1. The bundled [New Computer Modern Math Book](https://ctan.org/pkg/newcomputermodern) uses the GUST Font License, as listed in the [Typst assets notice](https://github.com/typst/typst-assets/blob/main/NOTICE).

Run the following in the paper directory with the required fonts available. To reproduce the static Korean weights on a system with variable fonts, use the Typst options `--ignore-system-fonts` and `--font-path` pointing to a directory containing the static Pretendard and Liberation Sans fonts.

```text
typst compile Directed-LDD-Minor-Free-EN-HJ-Yeo.typ
typst compile Directed-LDD-Minor-Free-KO-HJ-Yeo.typ
typst compile --input standalone=1 bridge.typ ../figure.svg
```

The article is a preprint. No priority claim is made. Human expert review has not yet taken place.

# Further prior work

Added on 28 December 2026 after a second literature search.

- [Salmasi, Sidiropoulos and Sridhar, On constant multi-commodity flow-cut gaps for directed minor-free graphs](https://arxiv.org/abs/1711.01370) treat uniform demands on series-parallel digraphs and digraphs of bounded pathwidth.

# 선행 연구

평면 유향 그래프의 O(log² n)(Kawarabayashi, Sidiropoulos), 경로폭에 비례하는 손실(An, Filtser), 모든 유향 그래프의 O(log n log log n)(Bringmann 등, Li)이 알려져 있었습니다. Salmasi, Sidiropoulos, Sridhar는 균일 수요에서 직렬 병렬 그래프와 경로폭이 작은 그래프를 다뤘습니다. 고정 마이너를 제외한 모든 그래프에서 O(log n)을 얻은 앞선 결과는 찾지 못했습니다. 조사만으로 우선권을 판단할 수는 없습니다. 논문 제목과 정리 번호는 위의 영문 목록에 있습니다.
