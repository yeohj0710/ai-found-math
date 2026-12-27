# Checks for perfect subtrees

In this repository the programs described here are in `code/perfect` and the manuscript is in `paper/perfect`. Run `python -B check.py` inside `code/perfect`. Paths below refer to the original layout with one manuscript per study.

Run with Python 3.10 or newer from a copy of this directory.

```text
python -B check.py
```

The test uses only the standard library. No compilation or external data are needed. It runs in under a minute on one core.

For each binary word of length one through ten the program checks that the two maximal frequencies never increase and that their sum is bounded by four times the actual number of matches. It uses raw scores, disjoint scores and alternating scores starting with raw. Ties use the least ordered pair of integer identifiers.

For the four-cell calculation it uses five test patterns, including an equal middle pair, with separate copies of pairs and six copies of the full string. Unique integers separate the copies. Each full greedy run produces the three two-cell labels and the designated four-cell parent. The program checks (1) on those witnesses.

The proof is independent of all tests. The enumeration concerns these finite inputs and score choices only.
