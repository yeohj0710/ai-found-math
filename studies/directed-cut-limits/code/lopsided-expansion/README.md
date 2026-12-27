# Finite examples

In this repository the programs described here are in `code/lopsided-expansion` and the manuscript is in `paper/lopsided-expansion`. Run `python -B check.py` inside `code/lopsided-expansion`. Paths below refer to the original layout with one manuscript per study.

Run from the study directory with Python 3.10 or newer.

```sh
python -B code/check.py
```

The program uses the Python standard library and one thread. It needs no data files or compilation. No check takes over a minute in the test run. Keep assertions enabled.

Expected output

```text
Exits: 6 profiles, 10 pairs, 8 closed sets, 4096 vertex subsets
Paths: 100 profiles, 199 obstructed pairs, 85 last arcs deleted, weak diameter 4
Cube product: 9 subgraphs, 6382 cuts, both objectives
```

These are small deterministic examples. The proof is independent of them.

- **Exits.** The two profiles are overlapping windows of a uniform nondecreasing triple on a chain of size three. The program checks the direction of the closed-set probability change and both path-occupation estimates for every cut. All counts and costs here are integers after scaling.
- **Paths.** The families are the empty family, each of two different one-symbol rows on its own, and one empty row. The program enumerates every nondecreasing profile of length nine and all shifts supported by a common length-ten sequence. Breadth-first search checks the distance obstruction, the shifts that prepend an empty family, and weak diameter after testing five positions. A pair counts as obstructed when its initial family does not precede the target's last family.
- **Cube product.** The base graph is a directed triangle with outgoing costs 2, 3 and 4. The other factor is any connected induced subgraph of a square with at least two vertices. The program tests every nontrivial cut with both normalizations. Costs are exact integers after scaling. It evaluates logarithms in floating point and requires a gap greater than 1e-10 between the best mixed cut and the best cut of the cube alone.

The examples do not sample the large Poisson process or estimate asymptotic constants.

## Paper sources

The papers use Typst 0.15.1 and its bundled fonts, plus static DejaVu Sans (regular and bold) and static Pretendard (regular, medium, semibold, bold and extrabold). Use a directory named `fonts` with the listed static files for the commands below. These font files are not distributed separately here. The references are typeset in `study.typ` and the same records are provided in `references.bib`.

```sh
typst compile --ignore-system-fonts --font-path fonts paper/Lopsided-Expansion-EN-HJ-Yeo.typ
typst compile --ignore-system-fonts --font-path fonts paper/Lopsided-Expansion-KO-HJ-Yeo.typ
typst compile --ignore-system-fonts --font-path fonts paper/figure.typ figure.svg
```

The diagram in each paper and the overview SVG share the same Typst source. Rendering the papers is optional for running the checks.
