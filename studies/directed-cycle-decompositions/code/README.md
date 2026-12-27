# Finite checks

Run from the study directory with Python 3.10 or newer.

```sh
python code/check.py
```

The script uses only the standard library. Leave assertions on. It needs no compiler or input data and took under one minute on one core. The fixed seed is 104729.

Expected output

```text
pairings, valid base tours, deletion tests: 945 22 1968
array damage tests: 6044
layered examples, projected port pairs, distinct projections: 36 18096 5256
weighted cycles, break and shift cases: 985 6321
```

- The first check enumerates all pairings of ten positions. It keeps those for which contracting each pair gives ten different arcs in an oriented graph on five vertices. It checks the two cycles and compares the deletion count and weak diameter before and after projection on selected deletions.
- The second checks arrays with one to six ports, all sets of up to two erased arcs, and a sample of larger erasures. It compares the number of damaged ports with the number of erasures and verifies mutual reachability of good ports.
- The third uses small balanced constructions with two copies, three families of internal channels, four radii and three choices of extra size. It checks degrees, orientation, strong connectivity and all reachable pairs of ports in the same layer within the given radius. The last count includes only pairs projecting to distinct vertices. The block counts serve as lower bounds on passage lengths. These examples use small parameters independent of the size condition in the proof.
- The last check enumerates all length assignments from {0,1,2} on both directions of a triangle and from {0,1} on a four-cycle. For integer lengths, every half-open unit interval of shifts has one rank pattern for a fixed break. Counting its left endpoint gives its exact contribution to the integral. The code verifies both ordered inequalities after multiplying by the smaller circumference. When this circumference is zero all distances vanish.

None of these finite checks is needed for either theorem. They do not provide an upper bound on the worst deletion count.
