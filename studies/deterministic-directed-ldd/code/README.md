# Checks of the directed decomposition

Python 3.10 or later, standard library only. From this directory run

```text
python -B check.py --suite all
python -B check.py --suite sampled --seed 761009 --cases 257
```

Both commands use assertions. Leave Python optimization disabled. Neither command requires compilation. Each took under one minute on one CPU core in the test environment. No input files or network access are needed.

## Test data and checks

The default suite runs seven fixed instances, all 729 assignments of three arc states to the six ordered pairs of three classes, and 80 seeded instances. The three states are absent, zero length, and length greater than half the chosen diameter. A positive loop fixes the rounding branch in the exhaustive cases. The second command uses a separate seed and 257 new instances. All generation rules are in check.py.

A class of size a represents a bidirected path on a vertices with all internal lengths zero. External arcs touch the first vertex. Every distance from or to a center is constant on each class, so an entire class goes to one side or to both children. Its internal contribution to volume is exactly a + 4(a - 1), and its aggregate price starts at a. These graphs exercise the theorem's full constants without allocating a huge vertex array.

The program computes the bounded integer metric, builds trees, updates prices, produces label intervals and indexes arc deletion ranges. It independently routes each vertex at every integer time and compares every retrieved deletion set with the backward arcs. It checks the time-shift inequality, component diameters by transitive closure and original distances, price totals, multiplicities and marginal bounds. Zero arcs, parallel arcs, loops, asymmetric reachability and both outside cuts are covered.

| Command | Instances | Nontrivial blocks | Indexed outcomes | Time-shift comparisons |
| --- | ---: | ---: | ---: | ---: |
| all | 816 | 18,850 | 120,190 | 402,830 |
| sampled, second seed | 257 | 6,425 | 106,600 | 545,575 |

All assertions passed. The four single-set cases in the default suite are checked separately from the indexed outcomes.

## Scope

This is a small exact reference checker. It uses direct set copies, all-pairs distances and a fixed tie rule that inspects both searches. Its sparse range index descends from the root. These choices facilitate checking, and they do not implement or benchmark the paper's asymptotic running time. The proof does not depend on the tests.
