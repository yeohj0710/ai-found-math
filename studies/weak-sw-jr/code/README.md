# Checking weak-SW-JR

The PDF gives a mathematical proof. The Python program tests the reduction on small graphs. It is supplementary and is not needed for the proof.

Run from the extracted directory with Python 3.9 or later and no external packages.

    python -B -O check_weak_jr.py

The script enumerates all labelled simple graphs on one through five vertices. For the cut construction it tests every nontrivial target from one through the edge count, verifies voter and candidate promises, computes the maximum compatible group over binary words and compares it to the maximum cut by explicit bipartitions. Through four vertices it also checks subsets of voters directly. It tests the clique construction separately at every target from one to the vertex count. Finally it compares the one-restriction formula to enumeration on 500 fixed-seed profiles.

Expected totals

* 5,325 graph and threshold pairs for the cut construction, including 205 direct group checks.
* 5,405 pairs for the clique construction.
* 500 profiles for the one-restriction formula.

Each block has two unelected candidates (bits 1 and 2) and one elected candidate (bit 4). Add bits to obtain an approval mask. A row records one voter. Identical masks in different blocks refer to different candidates. The no-duplicate promise applies to the main cut construction.

A small example uses a triangle. There are six edge voters. A cut separates at most two of the three edges. At threshold 2 the specified committee violates weak-SW-JR. At threshold 3 it satisfies weak-SW-JR. Run cut_election(3, [(0,1),(1,2),(0,2)], t) for each value of t, then apply direct to the returned rows. The predicate direct returns True for a violation.

Original question and definitions
https://arxiv.org/pdf/1711.06030#page=11
https://arxiv.org/pdf/1711.06030#page=8

Source problem
https://doi.org/10.1016/0304-3975(76)90059-1

The TeX source can be compiled with XeLaTeX and Times New Roman or TeX Gyre Termes. The proof does not claim historical priority.
