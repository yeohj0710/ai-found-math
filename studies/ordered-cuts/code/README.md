# Finite checks

From the study root use Python 3.10 or newer.

```text
python -B code/check.py
```

Only the standard library is needed. The single-process check uses integer and rational arithmetic. It has no compilation step and takes less than one minute on the test machine. Tested with Python 3.14.2. No files or external data are required beyond the script.

```text
Directed rounding: 560 profiles, 144618 short arcs, cut cost 35172.
Nested intervals: 1152 tests, 62 chains with ties, 1090 stable tests.
Endpoints: 6540 stage inequalities, 1073 stable tests ending early.
Undirected rounding: 3492 joint laws checked exactly, up to 17 labels.
Prefix construction: 512 edge subsets, minimum deletion 6/9.
Layering: static cut 4, layered cut 77 on 20 transitions.
Time expansion: 20 finite cuts, 1225 traces on a 48-time block.
```

## What the checks cover

1. The directed search uses four labels. It forms every short arc between the chosen profiles, uses rational midpoints in the local score, checks step labels and verifies the global cost and all zero-length constraints.
2. The nested intervals have branching two, window width three and scale ratio eight. These small parameters test the pointwise inequalities, including the translation step, for six monotone selectors. It checks that the count is full from the last mark index onward. On event (7) it checks each of the six interval inequalities before summing, including empty intervals and the final singleton. In 1,073 such tests that last index precedes the end of the grid. The test also exercises failures of (7). It does not estimate the probability bound used with the larger theoretical parameters.
3. The undirected search propagates exact joint distributions for pairs of profiles over seven domain sizes. It checks the support interval, the transformed norm bound and the full recurrence, including when the recursive height changes.
4. One level of the prefix encoding uses the reduced alphabet of size five. The program compares all endpoint demands with disjointness, checks adjacency and enumerates every subset of the nine internal edges. Edges joining terminal leaves need not be cut because any such deletion costs one.
5. A five-vertex directed instance is solved by enumerating original cuts and by dynamic programming on reachable source sets across layers. This checks the two-sided comparison of cut values.
6. For a four-vertex network the time check uses the latest source times that can reach each vertex. These values can only increase along waiting arcs. A physical arc going to a smaller value must be deleted. Conversely a labeling respecting waits, source lower bounds and sink upper bounds gives a valid cut by deleting these arcs. In this example delays from two onward allow two disjoint routes at all departure times through the penultimate usable transition. The final test separately checks the coarse terminal labels and all traces of one free vertex in a three-terminal block.

These tests illustrate individual steps. They do not enter the proofs.

## Paper sources

The two entry points import `paper/study.typ`. Use Typst 0.15.1 with its bundled fonts. In a directory called `fonts`, supply static DejaVu Sans (regular and bold) and static Pretendard (regular, medium, semibold, bold and extrabold). See `sources.md` for licenses. Run these commands from the study root. The references are typeset in the source, with bibliographic records in `paper/references.bib`.

```text
typst compile --ignore-system-fonts --font-path fonts paper/Ordered-Cuts-EN-HJ-Yeo.typ paper/Ordered-Cuts-EN-HJ-Yeo.pdf
typst compile --ignore-system-fonts --font-path fonts paper/Ordered-Cuts-KO-HJ-Yeo.typ paper/Ordered-Cuts-KO-HJ-Yeo.pdf
typst compile --ignore-system-fonts --font-path fonts paper/figure.typ figure.svg
```

Typesetting is optional. The PDFs and SVG are included. The supplied files were built with Typst through the Python binding. The command-line forms above are provided for installations with the same fonts.
