# Finite checks

From this directory run

```
python -B check.py
```

Python 3.10 or later, standard library only. No compiled step or external input. The checks run in seconds. Do not use -O. The proof does not rely on the checks.

- The counting lemma is tested on every family of subsets of four points at d=2,3, including the empty family. This tiny case checks conventions and often has a trivial numerical upper bound.
- For q=2 and d=2 each of the four lines can remain unchanged or flip one of four labels. Of the 625 joint assignments, 280 lose VC dimension two. This lies outside the sufficient large-plane condition.
- The rings in the diagram mark (1,1) and (3,3), in that order.
- Two deterministic random seeds generate additions and deletions with total per-row budget k. The code streams every graph and checks whether all binary traces occur on one candidate subset. A witness proves success on that instance. This is not an exhaustive edit search on large planes.

All test data are generated in memory. The examples use q=101, d=2, k=50 and q=37, d=3, k=2. The seeds are 29 and 30. The checker uses only integer arithmetic for the sufficient condition.
