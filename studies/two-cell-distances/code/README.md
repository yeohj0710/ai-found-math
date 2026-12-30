# Finite checks for two-cell distance decoding

Use Python 3.11 or later with the standard library. Run these four independent commands in this directory. Leave assertions enabled.

```text
python -B grid_pair_check.py
python -B pair_graph_check.py
python -B entry_grid_check.py
python -B finite_pattern_check.py
```

The concatenated output in this order is in expected.txt. Each command was under one minute in the replay. No compilation, external data or network is required. The scripts use fixed seeds where applicable.

- grid_pair_check.py builds six integer examples of the undirected graph, checks terminal paths and tests whether two marked edges identify their request.
- pair_graph_check.py tests projective contraction, cancellation and the case where an internal equation determines a root. The binary enumeration fixes a zero vector and chooses three of the remaining 63 vectors. The randomized and odd-cycle tests also exercise loops and other fields. With only two marks the stated obstruction fails.
- entry_grid_check.py constructs five isolated directed regions. For these finite tests the alphabet and the width of the final trees vary independently. Shortest routes into the bulk are compared with routes through a fixed middle state. The latter satisfy the weaker direct-offer test even where strictly longer. These checks concern the local graph, not the asymptotic number of calls.
- finite_pattern_check.py tries all sum patterns for four small requests with at most four cells. It compares a tagged example with one lacking independent increments. It also checks singular polynomial examples and signed patterns. Its radix choice is for this fixed small test, separate from the asymptotic construction.

The proofs in the paper are independent of all four checks.
