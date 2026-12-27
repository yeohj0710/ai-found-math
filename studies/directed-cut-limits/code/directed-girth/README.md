# Finite checks for directed girth and recursive sparse cuts

In this repository the programs described here are in `code/directed-girth` and the manuscript is in `paper/directed-girth`. Run `python -B check.py` inside `code/directed-girth`. Paths below refer to the original layout with one manuscript per study.

Use Python 3.10 or later with its standard library. The checks are single-process, need no compilation and took less than a minute in the test run. They write no data. Run from the study root with assertions enabled.

```text
python -B code/check.py
```

Expected output

```text
Independent bit inequalities: 4096
Permutations on eight wires: 40320
Cyclic coordinate cuts: 4096
Cycle costs (1, 1, 1, 1) vertices 17856 arcs 35712 cuts 52
Cycle costs (1, 1, 1, 2) vertices 33984 arcs 67680 cuts 52
All checks passed.
```

## What the checks cover

- The inequality in Section 17 is tested for all 512 Boolean tables of size three by three with independent laws proportional to (2,3,7) and (1,5,9). The eight functions use the powers 0, 1/8, 1/2, 7/8 and 1, plus entropy, the smaller-side logarithm and the product. The test uses coefficient 8 on the second expectation and floating-point tolerance 1e-12.
- A network with eight wires uses three levels of recursion. The program starts with the identity and closes the set of possible orders under each successive switch in the fixed stages. It checks simplicity and all 8! permutations.
- For a directed triangle with costs (1,2,3), unit circulation and four phases, the program checks (20) and the bound on mixed mass for every cut, including the two trivial ones.
- Two four-cycles with the indicated costs and unit circulation give finite constructions with three phases, six indices and two cube directions. Only the first input is balanced. Both tests concern the construction and local inequalities at small sizes. They do not use or test the asymptotic hypotheses of Section 4.
- The program checks simplicity, degrees, strong connectivity within each layer, counts between neighbors, the wrap count and acyclicity after removing wraps. It tests (22), the count of wrongly placed roots and the cost bound before applying (25). Each graph has 16 cuts by whole layers and 36 additional cuts. Each of 12 trials selects whole blocks, flips 32 individual vertices, then makes a separate vertex-level choice. The random seed is 37. All graph tests use integers.

The mathematical proofs do not depend on these checks. The program does not search for minimizing cuts in the large asymptotic examples.

## Paper sources

The two entry points import `paper/study.typ`. Use Typst 0.15.1 with its bundled fonts. In a directory called `fonts`, supply static DejaVu Sans (regular and bold) and static Pretendard (regular, medium, semibold, bold and extrabold). See `sources.md` for licenses. Run these commands from the study root. The references are typeset in the source, with bibliographic records in `paper/references.bib`.

```text
typst compile --ignore-system-fonts --font-path fonts paper/Directed-Girth-EN-HJ-Yeo.typ paper/Directed-Girth-EN-HJ-Yeo.pdf
typst compile --ignore-system-fonts --font-path fonts paper/Directed-Girth-KO-HJ-Yeo.typ paper/Directed-Girth-KO-HJ-Yeo.pdf
typst compile --ignore-system-fonts --font-path fonts paper/figure.typ figure.svg
```

Typesetting is optional. The PDFs and SVG are included. The supplied files were built with Typst through the Python binding. The command-line forms above are provided for installations with the same fonts.
