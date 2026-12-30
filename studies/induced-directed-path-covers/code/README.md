# Finite checks of the induced path cover

Use Python 3.10 or newer and its standard library. In the code directory, with assertions enabled, run

```
python -B check.py
python -B check.py --seed 905731 --number 211
python -B check.py --seed 841927 --number 263
```

Each command should print PASS. All three finished in under one minute each on the test machine. No external data, network access or compilation is needed.

| Input group | Graphs | Leaf occurrences in one group | Transitions tested |
| --- | ---: | ---: | ---: |
| Base | 737 | 12,113 | 67,341 |
| Random, seed 905731 | 211 | 8,604 | 72,648 |
| Random, seed 841927 | 263 | 10,201 | 80,836 |

The last seed was reserved for an additional run after the examples were designed. The base group includes all 729 assignments of absent, length zero and length one to the six ordered pairs of three distinct vertices at target one, and one loop example. The other seven cases exercise local hypotheses. Five enter the central construction directly after checking both ball conditions. One starts with unequal prices to force a small-ball overlap. Another enters the central construction with unequal prices so a cheap vertex can appear in both overlaps at once. These seven are conditional tests. The verifier uses a fixed out-then-in search priority on small graphs instead of interleaving machine instructions.

The checker recomputes induced distances by all-pairs relaxation and tests the price increase of calls with a rational lower bound on the logarithm. It verifies the leaf multiplicities and finds the earliest eligible heads for the original arcs in three copies of the block group. A shortest-path search over copy positions looks for a walk on which greedy lifting could fail before time 3Lh. In particular it includes zero cycles, parallel arcs and loops when present. This tests the group invariant without materializing the much larger repetition count of the theorem. The base run also tests 1,296 local coefficient cases, including 144 double overlaps, and 32,896 step budgets.

The mathematical proofs use no computer checks. These tests do not verify the random-permutation existence argument, the full symbolic range of parameters or the asymptotic running time.
