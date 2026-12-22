# Nine axis-parallel squares

Source of the first data set and counting argument: [M. Badger, Table 5.2 and Lemma 5.4](https://arxiv.org/html/2610.28504v1#S5.SS2). Each row lists the container side followed by the ordered tile sides. The second file extends the 23 examples, increases some sizes and adds two examples.

From this folder run

    rustc -O check.rs -o nine
    python verify.py nine

The solver orders square centers by x+y and x-y. Ties may be broken in either order. For any two labels in the same relative order, the horizontal center distance dominates the vertical one, hence suffices to separate them. For opposite orders the vertical distance suffices. Conversely, for fixed orders, assign each square the earliest left and bottom positions consistent with those pairwise separations. The two longest-chain recurrences compute these positions exactly. Thus integer sizes have integer optimal side, even when real positions are permitted. Every pair of orders occurs by successive insertions up to reflecting or rotating the container to place label 0 before 1 in both orders. A failed prefix cannot be repaired by adding labels.

For each witness p with listed side L, packing succeeds at L and fails at L-1. For each pair the componentwise sum fails at the sum of the two listed sides. Use the supplied integer vectors directly. Normalizing each vector separately before taking sums loses some strict inequalities. If a convex term in an exact minimum represented both endpoints optimally, convexity at their midpoint and homogeneity of the optimum would contradict the failed sum. The 25 witnesses therefore give a computational lower bound of 25 for this representation, including complete families of strategy costs. No matching upper bound, independent review or priority claim.

Observed checks: 23 cases and 253 pair sums for eight tiles, 25 cases and 300 sums for nine.


## Input not included

The 23 rows for eight tiles are Table 5.2 of M. Badger, [arXiv:2610.28504](https://arxiv.org/abs/2610.28504). They are another author's data, so this repository does not copy them. To run that part too, save the rows as `badger-table-5-2.txt` in this folder, one row per line, container side first, numbers separated by spaces. Without the file `verify.py` checks only the 25 rows for nine tiles, which carry the result.
