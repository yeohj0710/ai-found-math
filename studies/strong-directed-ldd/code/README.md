# Verification of strong directed low-diameter sampling

Use Python 3.10 or newer with its standard library. Run these commands in the code directory, with assertions enabled.

```
python -B check.py
python -B check.py --seed 729148 --number 257
python -B check.py --boundary 661327
```

All three checks finish with PASS. They require no compilation, network or separate input files. Each took less than one minute on the test machine.

| Run | Graph traces | Central enlargements | Rounds with undecided vertices |
| --- | ---: | ---: | ---: |
| Base | 734 | 4 | 2 |
| Additional random graphs | 257 | 0 | 0 |
| Additional boundary graphs | 96 | 90 | 74 |

The base run also checks 22,036 intervals for the geometric radius law, 83,456 intervals for the two ranges of the central construction, and 768 diameter budgets, using integer or rational arithmetic. Its graph traces include all 729 choices on the six ordered pairs of three classes with each arc absent, free or of length D/4. The additional seed values were reserved for checks after the proof.

## What the checks establish

Each class represents a bidirected path with length zero. Its first vertex carries the external arcs. This realizes the large number of vertices needed for the nontrivial branch without allocating the full graph. For class size a the total volume before external incidences is 5a−4. The unit loop fixes the minimum positive length and has no effect on the graph after simplification. The diameter target is 2²³.

Every vertex of a class is at zero distance in both directions from its representative, so the closed-ball tests never separate the class. The checker uses exact eligibility at the nominal threshold. It visits all candidate classes in a possible order and uses selected supported radius values. It compares shortest path searches with a separate distance computation, tests the internal diameter of each enlarged center set, compares explicit cuts with the order of the parts and recomputes the remaining directed distances after deletion.

The proof is independent of these checks. The graph traces cover particular choices. They do not simulate the marking probabilities, test the distribution over all executions, or measure the asymptotic running time.
