# Finite checks

Use Python 3.10 or newer from the study root.

```text
python -B code/check.py
```

The script uses one process, integer arithmetic and only the standard library. It has no compilation step. It ran in less than one minute on the test machine with Python 3.14.2. The expected output is

```text
Translation: 9720 trials, 3564 outside the chosen subset.
Retained: 1994 stable, 1971 ending early, 7976 interval inequalities.
Toy: 55455 subsets, unique minimum of size 3, 81 acyclic minima of size 5.
Exchange: 341 first levels on 4096 vertices, both parts acyclic.
```

## Coverage

1. The window test uses width two, branching three, scale ratio eight and fixed thresholds at three quarters of each scale. It visits every chain and tests four monotone selectors. It uses the full index set or rounds outputs down to one of four specified subsets with a fallback of one. The translation inequality uses all six sampled indices in each run. The variation recurrence and stable interval implications are checked on the retained indices. Empty intervals, early last marks and failures of stability all occur. This test does not estimate the probability bound at the paper's parameters.
2. The example of order 24 uses a directed triangle, two private returns of four arcs from each triangle vertex to itself, and a common sequence of three singleton layers. The test checks strong connectivity, the vertices on shortest cycles and every set of size at most five. This is a small illustration of the additional layer cost in Section 7. It uses an elementary base graph.
3. The exchange in Section 8 is tested at the stated size threshold. A directed cycle of length 1024 has a common sequence of 1024 layers of width three. The cycle is the given feedback set. For every eligible first level the program selects a second level disjoint from the first, then tests both induced subgraphs by deleting sinks.

The proofs are independent of these tests. The large construction in Sections 4-7 is not materialized.

## Paper sources

The two entry points import `paper/study.typ`. Use Typst 0.15.1 with its bundled fonts. In a directory called `fonts`, supply static DejaVu Sans (regular and bold) and static Pretendard (regular, medium, semibold, bold and extrabold). See `sources.md` for licenses. Run these commands from the study root. The references are typeset in the source, with bibliographic records in `paper/references.bib`.

```text
typst compile --ignore-system-fonts --font-path fonts paper/Cyclic-Feedback-EN-HJ-Yeo.typ paper/Cyclic-Feedback-EN-HJ-Yeo.pdf
typst compile --ignore-system-fonts --font-path fonts paper/Cyclic-Feedback-KO-HJ-Yeo.typ paper/Cyclic-Feedback-KO-HJ-Yeo.pdf
typst compile --ignore-system-fonts --font-path fonts paper/figure.typ figure.svg
```

Typesetting is optional. The PDFs and SVG are included. The supplied files were built with Typst through the Python binding. The command-line forms above are provided for installations with the same fonts.
