# Finite checks for the Re-Pair lower bound

In this repository the programs described here are in `code/lower` and the manuscript is in `paper/lower`. Run `python -B check.py` inside `code/lower`. Paths below refer to the original layout with one manuscript per study.

From a copy of this directory, use Python 3.10 or newer with assertions enabled.

```text
python -B check.py
```

The command uses only the standard library. The full check took 32 seconds on one core of the test machine. It compiles no programs and needs no network, data files or random input. Seeds for the small randomized examples are fixed.

## What is checked

- `waves.py` implements the nested shift sets, cyclic route assignments, masks, body spellings and scan order. The function `records(d, h)` generates the mathematical records lazily with the stated constants. It returns each body in tiles, its weight, and its sharing key. A missing key denotes an individual record. Each item stands for one record at each translate in the second vertex coordinate, each with two new private guards. The tests never expand an integer weight into copies.
- The degree identities are checked for depths 4 through 100. At depth 4 the test expands and reparses 768 sample bodies with 256 layers of edges and width 576. It also enumerates a smaller system with six layers of edges, final degree six, width 36 and three routing choices per list. It checks every representative body in that system. Pair counts are grouped by translation of the vertex coordinate. The largest checked ratios of competing body counts to the frequency baseline are 0, 0, 0.803255 and 0.669379, rounded to six decimal places.
- `check.py` checks the cyclic count table and all 24 formal orders for the last four small codes. The test covers the two possible delimiter outcomes. It does not assume every order is a greedy order on every input.
- Three short versions of the binary preparation run actual greedy scans of 124,574, 124,611 and 124,587 bits under raw, disjoint and alternating scores. Each recovers the designated suffix. The examples use much smaller repetitions than the proof. Five separate tests examine a single alphabet expansion, from sizes 16 through 40. The final test verifies the shrinkage of the full-scan comparison rounds on every binary word of length one through nine.

## One data letter with the original constants

Run `python -B singleton.py` for this part alone. It is included in `check.py`. The program uses all 120 list blocks with T₀ = 2,000, B = 4,096, b = 5,384,014 and E = 538,401,500. The level-zero symbols are numbered by the order of left-right combinations in Section 13, with the right index varying fastest. The calibration order is 1 through 15, then 0. The list is in the order of i, e, f. The top-level data pair has indices (0, 5) and the spare has indices (4, 7). The test uses token IDs −1 and −2 for the bits, then −3, −4, ... for successive replacements, breaking ties by the least ordered pair of IDs.

A directed acyclic graph of concatenations stores the entire 264,747,098,176,014-bit input. Each scan passes a pending token through joins, including every block boundary. The two cuts have no protection in this simulation. A separate traversal looks for each original bit coordinate after every complete scan, including the last. If the target falls inside a token, the test fails. The calibration join must have raw count one from scan 24, and the spare-data join must have raw count one once the 20 definitions are complete.

The graph computes raw and disjoint frequencies by adding the contributions at every concatenation. Joining equal end runs of sizes u and v adds one to the disjoint count exactly when both are odd, by subtracting the two separate half-length floors from the floor for u+v. During a scan the only pending input is a possible first symbol of the target. The test compares this method with direct scans on every binary word of lengths 1 to 7 and all four targets.

| Scoring | All 20 definitions ready | Total scans | Final length |
| --- | ---: | ---: | ---: |
| Raw | 513 | 2025 | 1045 |
| Disjoint | 497 | 1905 | 1165 |
| Alternating, raw first | 513 | 1905 | 1165 |

Both cuts survive in all three runs and the original data suffix ends as a single token. The program also checks the threshold in (3) by integer arithmetic.

These checks do not establish the inequalities for unbounded sizes. They do not generate a complete word of the length in the theorem. The proofs are independent of the checks.
