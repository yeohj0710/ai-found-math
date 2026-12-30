# Checks for the folded graph

Python 3.11 or later with the standard library suffices. Run the following four commands in this directory with assertions enabled.

```text
python -B prefix_class_check.py
python -B prefix_graph_check.py
python -B fold_trace_check.py
python -B fold_price_check.py
```

The concatenated output in this order is in expected.txt. No compilation, external files or network access is required. All random seeds are fixed. Each script took less than one minute in the replay.

- prefix_class_check.py tries all 65,536 relations on two copies of the four binary words of length two. It bounds class density on all subrelations, checks discards and counts surviving edges. It also tests 140 larger relations. The negative controls lose the origin when a final letter overwrites the old one and identify a collision when a destination prefix is unknown.
- prefix_graph_check.py constructs five small unit-length graphs with trees and a path attached. Breadth-first search verifies the optimum, its uniqueness and each marked path for every terminal pair. It also checks that a cap forces the increments in every tight class. For the fully subdivided small graphs, the separation cost is one plus the explicit overhead bound in Section 3. This is smaller than the convenient asymptotic choice in the paper.
- fold_trace_check.py computes the minimum number of transitions and the greatest possible count of runs among minimizers, through dimension eight. It checks every start and end layer and set of required coordinates, using consecutive nearly equal bands. A separate two-coordinate example shows what goes wrong when the order repeats.
- fold_price_check.py uses integer arithmetic in sixteenths. It exhausts 729 small distance tables under selected price and slack choices. It then checks walks through specified vertices in signed networks. It compares explicit enumeration with the minima for an exact arc count after padding by zero loops. It repeats the comparison of coverage with one vertex removed.

These tests illustrate individual steps. The proofs do not depend on them.
