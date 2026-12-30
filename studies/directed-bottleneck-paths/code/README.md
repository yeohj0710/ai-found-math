# Small checks of single-source bottleneck paths

Use Python 3.11 or later with assertions enabled. No dependencies beyond the standard library. Run these commands in order in a separate copy of this directory.

```
python -B deferred-test.py all 3
python -B deferred-test.py sample 640173 3200
python -B batch-sim.py 781041 4500
python -B group-test.py 531883 3000
```

The combined output on the test interpreter is in `expected.txt`. The checks do not download data or modify files. The assertion outcomes matter. Exact counts from pseudorandom trials may vary by interpreter version and iteration order.

## Numerical rules

- The exhaustive run enumerates all 1,957 directed graphs with a strict ranking on the selected arcs on three named vertices, with no loops or parallel arcs. It tries all three group size limits. It explores a bounded family of nested actions (one suppression per frame and depth up to three) and recovers values from the batches. Its seven printed rows are cumulative over arc counts from zero to six. It does not enumerate all executions of the paper algorithm.
- The sample run of the same program uses graphs on three through eleven vertices and a deeper stack. It checks the values against a direct solution.
- The stack simulation in `batch-sim.py` checks multiple simultaneous suppressions, partial returns, batches exceeding the budget, directed cycles, weights of either sign and ties. It uses direct prefix selection and a reference relaxation procedure. Recovered values must agree at every vertex.

## Local graph information

The group simulation checks a frozen view of blocks on graphs of degree at most three. It edits memberships, builds pair lists, holds incidences to future blocks and replays smaller groups. After insertions it compares the represented arcs, reachable sets and exit choices with full inspection of the graph.

## Limits

These are finite tests of separate invariants. They use explicit lists, sets and searches. They do not implement the complete time-bounded algorithm, build the universal lookup tables or measure its running time. The proof is independent of these checks.
