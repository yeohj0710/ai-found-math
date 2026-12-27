# Finite checks for recursive directed cuts

In this repository the programs described here are in `code/recursive-cuts` and the manuscript is in `paper/recursive-cuts`. Run `python -B check.py` inside `code/recursive-cuts`. Paths below refer to the original layout with one manuscript per study.

Run from this folder's parent, the study root. Python 3.10 or newer suffices. The program uses the standard library, one process and no downloaded data. It takes less than a minute on the test machine. No compilation is required. Leave assertions enabled.

```text
python -B code/check.py
```

Expected output

```text
Orders: 1606 strongly connected digraphs, 44968 weighted or unit cuts.
Centers: 2880 order and radius cases, 15 short arcs, 3 stopping positions.
Switches: 63488 placements, 220 cycles before and 125 after removal.
Equal lengths: 1066530 compressed cut cases, 54 strict comparisons.
Weighted paths: 21828 cuts, optimum 3, computed cost range 6 to 6.
```

## What the checks cover

- For all simple strongly connected digraphs on four labeled vertices, the program minimizes the backward cost over all orders, then checks suffix costs and smaller volumes. It uses unit costs and distinct powers of two. The arc positions are in lexicographic order.
- In a directed metric with 24 vertices it enumerates all orders of six centers and the four constant intervals of the radius law. It tests the stopping volume and the rank condition on every cut short arc and checks the harmonic upper bound using fractions. The example uses distances in units of 1/32.
- In a graph with six terminals and six switches it counts simple cycles by total provisional length, removes one switch and enumerates every placement of the internal vertices of the five remaining switches for every nontrivial terminal cut. It tests the correspondence between crossing switches and minimum outgoing cost.
- The equal-length example uses M = 12, h = 2 and c_i = 1. It checks every remaining branch count from 4 to 12 for six denominators. The first compression identifies equivalent branches by the membership bits of their two internal junctions. The second fixes only the total number z of private intermediate vertices included. The cheapest placement takes those between two included endpoints first, then those between opposite endpoints, then the others. Each excess or missing vertex relative to the middle range costs one. This gives the exact minimum for each count, since the crossing paths have fixed directional cost. In the cases designated safe every cheapest placement agrees with the endpoints on all paths with equal endpoint bits. The six denominators are the three exponents 0, 1/2, 1 and the product, smaller-side logarithm and entropy alternatives. The comparisons require a relative margin above 1e-9.
- A weighted example has a return of cost three and six forward branches with outer costs one and middle costs 32 times successive powers of two starting at 32. Three unit paths can use three distinct branches and share the return of capacity three. Thus the return alone is optimal. The test enumerates cuts in the components reached under either logarithmic normalization, including ties within relative tolerance 1e-12. It tracks the range over both choices at each step.

Counts and order tests use integers. The denominator tests with logarithms use floating point and serve as illustrations. The asymptotic proofs are independent of all the checks. The program does not generate the large random graph in Lemma 3.

## Paper sources

The two entry points import `paper/study.typ`. Use Typst 0.15.1 with its bundled fonts. In a directory called `fonts`, supply static DejaVu Sans (regular and bold) and static Pretendard (regular, medium, semibold, bold and extrabold). See `sources.md` for licenses. Run these commands from the study root. The references are typeset in the source, with bibliographic records in `paper/references.bib`.

```text
typst compile --ignore-system-fonts --font-path fonts paper/Recursive-Cuts-EN-HJ-Yeo.typ paper/Recursive-Cuts-EN-HJ-Yeo.pdf
typst compile --ignore-system-fonts --font-path fonts paper/Recursive-Cuts-KO-HJ-Yeo.typ paper/Recursive-Cuts-KO-HJ-Yeo.pdf
typst compile --ignore-system-fonts --font-path fonts paper/figure.typ figure.svg
```

Typesetting is optional. The PDFs and SVG are included. The supplied files were built with Typst through the Python binding. The command-line forms above are provided for installations with the same fonts.
