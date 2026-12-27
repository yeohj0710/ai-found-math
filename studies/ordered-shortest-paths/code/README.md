# Reproducing the counts and a directed input

Run these commands from this directory with Python 3.11 or newer. Keep assertions enabled.

~~~text
python check.py --verify
python check.py
~~~

The first command checks the mathematical conditions and compares the counts with `expected.json`. The second prints the same counts as JSON. Both use the Python standard library, one thread and no network. Neither needs compilation. No slow check is included. Each took under one minute in the reference environment with Python 3.14.

## What the examples show

- The first construction assigns disjoint intervals to five attached paths of three vertices. For each of the 120 permutations the program recovers the permutation solely from the relative order of separated vertices in the hierarchy.
- The other construction fixes the assignment of attached paths to be the identity. It uses independent shuffles for the leaf positions, with the seed recorded for each threshold. It has 1,024 spine vertices and four scales. Keys are multiplied by an integer to keep all gap comparisons exact. The distances within each attached path use smaller fractions than in the paper while preserving the order.
- The second test traces the 256 first separations for each of the thresholds 2, 4 and 8. It checks the gap restriction, the per-scale exception bound and the contribution of intact paths in long intervals. The counters `list_bounds` and `long_intervals` count checks, including checks on the same interval at different values of the parameter. The small diagnostic values of that parameter exercise the counting implications. The asymptotic proof uses a larger range.

The tests cover finite implications in Sections 3 and 4. They do not establish the tail bounds, measure running time in the comparison model or test any external shortest-path implementation. The proofs are independent of the programs.

## Implementation

`hierarchy.py` builds the hierarchy of marked components described in Section 5. The tests choose fixed subdivision arities to exercise the specified examples. The program represents a set by the range of vertices whose last nodes are in its subtree. For each unmarked vertex and each adjacent mark, it finds the deepest bucket containing both extrema of their tree path. The vertex passes in this bucket because the whole path was connected to the mark at every enclosing split. Conversely, every passing component contains a mark, so some adjacent mark supplies such a path. The deepest child reached by this rule is the last node. This representation lets the test enumerate the sets and recover ordered separations without sorting all keys.


## One directed graph with overlapping triangles

Run this command in the same directory to create a new file. It uses Python 3.11 or newer, the standard library and one thread. It needs no compilation and took under one minute with Python 3.14.

~~~text
python digraph.py --seed 0 --write graph.json
~~~

The command refuses to overwrite an existing file. Omit `--write graph.json` to run in memory. The generated JSON separates the graph in `input` from the answers. Vertex identifiers run from 0 to 16,386. Each arc is an array `[tail, head, weight]`. The source is 0. The `answer` object holds distances and parents indexed by vertex, with parent −1 at the source. The weights and distances have been multiplied by `scale` to make them integers. Changing the seed changes the sampled permutations and matchings while keeping the same directed edges.

The parameters of Section 7 are n = 4,096, N = 512, H = 2, k = 8, u = 2 and τ = 1. With seed 0 the summary is

~~~json
{"arcs": 262192, "max_outdegree": 20, "regions": 64, "scale": 8847360, "vertices": 16387}
~~~

The program runs Dijkstra independently, checks unique tight incoming arcs, checks the weight gaps and finds two distinct triangle witnesses for every arc. It also inspects all 64 path regions after the guard and prefix vertices have been removed. Every remaining edge crossing such a region meets its last pair. Every step inside changes position by at most one.

For the connectivity test the first two vertices in distance order are adjacent, and every later vertex has at least two earlier neighbors. After deleting one vertex, each surviving later vertex still has an earlier neighbor. Induction gives connectivity of every remaining prefix. The same test in reverse gives the suffix claim. All edges are bidirectional.

### Fixed permutations for this example

Instead of sampling the four cross permutations, use translations by 1, 8, 64 and 512 modulo 4,096. For any set I of size r at most 2,048 let f(a) count elements of I + a outside I. Let U count the distinct outside elements reached by the four translations together. Splitting at I + b gives f(a + b) ≤ f(a) + f(b). Thus f(a) is at most U times the sum of the four base-eight digits of a.

Those digits sum to 14 on average. A uniformly random offset moves each element of I to a uniform position. Hence r/2 ≤ r(1 − r/4,096) ≤ 14U, which proves the r/32 expansion requirement in the paper for this example.

This is one finite input for inspecting the graph construction. It does not certify asymptotic probabilities or any running-time lower bound.

## Paper sources

With Typst 0.15 and the static Pretendard fonts installed, run the following commands from the sibling `paper` directory. The checked build used the Typst 0.15.2 Python package and only the static Pretendard files alongside the built-in fonts.

~~~text
typst compile "Ordered-Shortest-Paths-EN-HJ-Yeo.typ"
typst compile "Ordered-Shortest-Paths-KO-HJ-Yeo.typ"
~~~

The two sources share `layout.typ`, `plot.typ` and `bibliography.typ`. All graphics in the papers are drawn locally by the sources. The function `overview()` in `plot.typ` combines the diagrams used in `figure.svg`.
