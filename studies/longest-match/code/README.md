# LongestMatch checks

Run from this directory with Python 3.11 or newer. Use the standard library and keep assertions enabled. There is no compilation, external data, network call or long-running job. All four commands took under a minute in the test environment.

```text
python -B check.py
python -B check.py --extended
python -B placements.py
python -B placements.py --extended
```

## General upper bound

The program `check.py` searches for the longest disjoint repeat directly across the right sides, including variables. It checks for every reachable state of the small inputs that the longest repeats contain only terminals. Each terminal symbol is a nonnegative integer. Each introduced variable is a distinct negative integer. A fresh definition is appended at every step. Expansion must recover the input at every state.

For the binary inputs the search keeps one input per complement pair and visits every distinct reachable ordered grammar. It considers every longest word and every disjoint choice of at least two occurrences. Different histories reaching the same ordered grammar are merged. A strict subfamily has fewer occurrences than a maximum disjoint choice. For each transition the program checks the terminal, variable, active-piece and total-piece counts for b = 1, 2, 3. The reference joins come from a recursively bisected input with equal subwords shared. The packing inequalities work for any such set of reference joins. The program does not solve the smallest grammar problem.

Each run of `check.py` adds four constructed words and a separate seeded set of random words. It tries one path per extra input with disjoint subfamilies. It also runs a full left-to-right replacement on every extra input for each b, testing the cumulative material bound in each length interval and the recurrence for each block. The proof does not depend on these finite checks.

| Measure | Default | Extended |
| --- | ---: | ---: |
| Binary lengths | 1 to 10 | 1 to 12 |
| Binary inputs | 1,023 | 4,095 |
| Reachable grammar states | 5,438 | 33,622 |
| Transitions | 4,415 | 29,527 |
| Strict subfamilies | 695 | 5,126 |
| Active-count tests | 13,245 | 88,581 |
| Extra inputs | 104 | 404 |
| Complete left-to-right executions | 312 | 1,212 |
| Cumulative interval checks | 998 | 3,862 |
| Cumulative block checks | 434 | 1,622 |

The default seed is 16421. The extended seed is 913582. The displayed random-run counts were obtained with Python 3.13.14. Different Python versions can make different seeded choices.

## Maximum disjoint families

The program `placements.py` uses the literal grammar routines in `check.py`. It generates every word of the form a^u b^v a^w with positive exponents through the indicated length. From every reachable grammar it compares the set of longest words and the multiplicities of all possible run length inventories after one maximum placement with the formulas in Section 6. Different placements that produce the same inventory count separately. An ambiguous case has more than one possible inventory for the chosen word.

| Measure | Default | Extended |
| --- | ---: | ---: |
| Lengths | 3 to 12 | 3 to 15 |
| Input words | 220 | 455 |
| Grammar states | 1,128 | 4,001 |
| Maximum disjoint families | 908 | 3,546 |
| Distributions | 524 | 1,984 |
| Ambiguous cases | 14 | 76 |
| Literal schedule lengths | 53, 171 | 141, 145, 319 |
| Longest integer queue schedule | 9,861 | 61,651 |
| Exclusion counts for fixed scales | 6,534 | 17,712 |

The literal schedules include small examples outside the sufficient hypotheses of Section 8. As a negative control the proposed schedule for m = 3 is rejected. The largest and second largest lengths are 15 and 7, so a split of the required kind is impossible. The larger schedules use only exact integer lengths. They test the ordered queue, conservation of the drop and the upper bound for the number of births in each band.

The final trials track the a-runs of Section 9. Each trial ends at its prescribed number of successful splits or at the next split that violates the sufficient spacing condition. A failed draw is recorded and never resampled. With Python 3.13.14, seed 7123 and s = 3 the sixth split put a new length too close to a dyadically rescaled old length. This is a failed sufficient condition for that trial. It does not establish that the run ends early. The other default trials (s = 4, 6, 8) and the extended trials (seed 59317, s = 3, 5, 7, 8, 9, 10) reached their checkpoints. The samples are diagnostics. They cannot certify an asymptotic probability or replace its proof.
