# Finite checks for implicit distance order

In this directory run the following commands, with assertions enabled, in separate ordinary Python processes. The only dependency is the Python standard library. The checks ran in a separate copy with Python 3.13.14. None is compiled or took a minute on the test machine. Their combined output in order is in expected.txt.

    python -B hierarchy_free_check.py
    python -B interval_pair_check.py
    python -B cell_count_check.py

The experiments test small parts of the proof. They do not extrapolate, and no conclusion depends on them.

## What is checked

* The first program enumerates every possible parent array on increasingly labeled trees of orders 2 through 7 and all allowed thresholds, and also checks larger examples. It uses ranks as keys and considers balanced and left-to-right binary subdivisions at several radices. It compares the fast choice of a stopping node with a path scan, then checks the size rule directly in the induced forest of each call. The program materializes sets and uses extra space for its checks. It is not the claimed time or space implementation.
* The second program decides by exhaustive recursion whether two small input orders on a fixed tree admit one common hierarchy with the path rule. A bit mask determines which optional vertices pass. The program tests all common ordered partitions by dynamic programming on the agreed prefixes. A repeated unary node can be removed. It compares the result with and without a prohibition on the predicted interval, then with and without a fixed suffix for a mobile vertex. Counts for each of the four cases give how many of 36 instances admit a common hierarchy.
* The last program checks the spare marked tiles and the two cuts bracketing each retained tile. Cases include displacements larger than needed for the proof. The counts report tiles and positions tested, followed by tests of the geometric sum bound. Random parts in the first and third programs have fixed seeds.

The number of vertex occurrences is summed over both the small and larger construction tests. The elementary tiles in the last test are illustrative small sizes, not a choice of the asymptotic threshold.
