# Exact finite checks

Run the following command in this directory with Python 3.10 or later. The program uses only the standard library. Keep assertions enabled.

```text
python check.py
```

The program checks one deterministic set of nonnegative integer lengths and one radius for each labelled loopless simple digraph on one to four vertices. It also runs 24 cases on cycles and wheels with loops, parallel arcs and asymmetric lengths, for 4,189 sampler cases in total. An additional 51 instances test the mass version and the step after removing a designated vertex. The random seed is fixed in the source.

In the sampler cases, distances and radius breakpoints are integers. The program integrates over every interval between breakpoints using rational probabilities, then recurses and computes individual arc marginals. It checks the two alternatives, the direction of the cuts, the size reduction, the original distances in every finalized intersection, the one-step bound and a bound computed from the integer recursion depth. The weighted cases also check that no short walk between still eligible endpoints visits an excluded separator vertex. The tests use the general formula with three paths, giving a quota of 1/32 with no first deletion, and 1/34 with one.

The program searches for small path separators by enumeration. It does not implement the efficient plane embedding algorithm, compute a graph minor structure decomposition or solve a minimax problem. It tests finite instances only. The proofs do not depend on the program.

Expected output

```text
PASS
after heavy 1
apex center 18
before heavy 1
path center 2075
path exclusions 4
quantile 6301
radius intervals 11329
sampler instances 4189
topological 7
weighted instances 51
```
