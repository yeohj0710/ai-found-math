"""Generate a sparse example from Section 7, with integer weights and answers."""

import argparse
import heapq
import json
from itertools import combinations, product
from pathlib import Path
from random import Random

from check import Builder

# These are the paper's n, N, H, k and u for the finite example.
CORE, SPINE, SCALES, K, EXTRA = 4096, 512, 2, 8, 2
SIZE = 4 * CORE + 1 + EXTRA
DEN = 30 * (K + 1)  # One unit here is eta = 1 / DEN in the paper.
R = 4 * CORE
SCALE = 2 * R * DEN  # Multiplier for the output weights and distances.


def original(rng):
    g = Builder()
    count = (SPINE - 2) // K + 1
    prefix = g.path(-1, (DEN * i for i in range(count)))
    spine = g.path(prefix[-1], (DEN * (count + i) for i in range(SPINE)))
    leaves = []
    ell = SPINE.bit_length() - 1
    for residue, h in enumerate(range(ell - SCALES - 1, ell - 1)):
        step = 1 << h
        for start in range(0, SPINE, 4 * step):
            origins = range(start + residue, start + step, SCALES)
            destinations = [i + 2 * step for i in origins]
            rng.shuffle(destinations)
            for i, j in zip(origins, destinations, strict=True):
                leaves.append(g.add(spine[i], g.key[spine[j]] + DEN // 2))
    gaps = [i * K for i in range(count)]
    rng.shuffle(gaps)
    arms = []
    for root, gap in zip(prefix, gaps, strict=True):
        step = DEN // (3 * (K + 1))
        arm = g.path(root, (g.key[spine[gap]] + step * j for j in range(1, K + 1)))
        arms.append(arm)
        leaves.append(arm[-1])
    end = g.key[spine[-1]]
    tail = g.path(spine[-1], (end + DEN * j for j in range(1, CORE - len(g.key) + 1)))
    assert len(tail) >= len(leaves)
    links = list(zip(leaves, tail[: len(leaves)], strict=True))
    return g.build(), arms, links, spine[0]


def pair(i):
    """Indices 0..CORE-1 are originals, CORE..2*CORE-1 are guards."""
    first = 1 + EXTRA + 2 * i
    return first, first + 1


def build(seed):
    rng = Random(seed)
    tree, arms, leaf_links, first_spine = original(rng)
    assert tree.n == CORE
    adj = [set() for _ in range(SIZE)]
    parent = [-1] * SIZE
    potential = [0] * SIZE

    def join(a, b):
        assert a != b
        adj[a].add(b)
        adj[b].add(a)

    def link(i, j):
        for a, b in product(pair(i), pair(j)):
            join(a, b)

    def matched(i, j, crossed):
        link(i, j)
        for h, v in enumerate(pair(j)):
            parent[v] = pair(i)[h ^ crossed]

    for i in range(CORE):
        for j, key in ((i, 2 * CORE * DEN + tree.key[i]), (CORE + i, (1 + i) * DEN)):
            a, b = pair(j)
            join(a, b)
            potential[a], potential[b] = key, key + 1
        if i:
            matched(tree.parent[i], i, rng.randrange(2))
            matched(CORE + i - 1, CORE + i, 0)
    for i, j in leaf_links:
        link(i, j)

    for v in range(1, EXTRA + 1):
        potential[v] = v * (DEN // 5)
    clique = [*range(EXTRA + 1), *pair(0), *pair(CORE)]
    for a, b in combinations(clique, 2):
        join(a, b)
    for v in clique[1:]:
        parent[v] = 0

    # Four translations with an exact expansion certificate, plus the identity.
    for offset in (0, 1, 8, 64, 512):
        for i in range(CORE):
            link(i, CORE + (i + offset) % CORE)
    remaining = 16 * SIZE - sum(map(len, adj))
    links, residue = divmod(remaining, 8)
    assert 0 <= links <= CORE and residue in (0, 2, 4, 6)
    for i in range(residue // 2):
        join(pair(CORE + i)[0], pair(CORE + i + 2)[1])
    for i in range(links):
        link(i, CORE + (i + 2) % CORE)

    # tau = 1 before scaling. Potentials are still in units of 1 / DEN.
    def weight(a, b):
        diff = potential[b] - potential[a]
        if parent[b] == a:
            return 2 * R * diff
        return 2 * R * max(0, diff) + SCALE - diff

    graph = [[(b, weight(a, b)) for b in sorted(row)] for a, row in enumerate(adj)]
    distance = [2 * R * x for x in potential]
    return graph, parent, distance, arms, first_spine


def shortest_paths(graph):
    """An independent Dijkstra run on the exported integer arcs."""
    dist = [None] * len(graph)
    dist[0] = 0
    queue = [(0, 0)]
    while queue:
        key, a = heapq.heappop(queue)
        if key != dist[a]:
            continue
        for b, w in graph[a]:
            new = key + w
            if dist[b] is None or new < dist[b]:
                dist[b] = new
                heapq.heappush(queue, (new, b))
    return dist


def validate(graph, parent, distance, arms, first_spine):
    assert len(graph) == SIZE and sum(map(len, graph)) == 16 * SIZE
    assert shortest_paths(graph) == distance
    assert len(set(distance)) == SIZE
    adj = [{b for b, _ in row} for row in graph]
    tight = [0] * SIZE
    for a, row in enumerate(graph):
        assert a not in adj[a] and len(row) == len(adj[a])
        for b, w in row:
            assert a in adj[b] and w > 0
            if a < b:
                assert len(adj[a] & adj[b]) >= 2
            diff = distance[b] - distance[a]
            assert 0 <= w - max(0, diff) < 2 * SCALE
            assert (w == diff) == (parent[b] == a)
            tight[b] += w == diff
    assert tight == [0] + [1] * (SIZE - 1)

    # Two surviving directions in the distance order certify the interval cuts.
    order = sorted(range(SIZE), key=distance.__getitem__)
    for seq in (order, order[::-1]):
        assert seq[1] in adj[seq[0]]
        earlier = set(seq[:2])
        for v in seq[2:]:
            assert len(adj[v] & earlier) >= 2
            earlier.add(v)

    # Inspect every boundary in the graph left after the prefix and guards.
    cutoff = distance[pair(first_spine)[0]]
    for arm in arms:
        region = {v: level for level, i in enumerate(arm) for v in pair(i)}
        assert len(region) == 2 * K and all(distance[v] >= cutoff for v in region)
        exits = set()
        for v, level in region.items():
            for b in adj[v]:
                if b in region:
                    assert abs(region[b] - level) <= 1
                elif distance[b] >= cutoff:
                    exits.add(level)
        assert exits == {K - 1}
    return {
        "vertices": SIZE,
        "arcs": 16 * SIZE,
        "max_outdegree": max(map(len, graph)),
        "regions": len(arms),
        "scale": SCALE,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--write", type=Path, metavar="NEW_FILE")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use Python with assertions enabled.")
    graph, parent, distance, arms, first = build(args.seed)
    summary = validate(graph, parent, distance, arms, first)
    if args.write:
        data = {
            "input": {
                "vertices": SIZE,
                "source": 0,
                "arcs": [[a, b, w] for a, row in enumerate(graph) for b, w in row],
            },
            "answer": {"distance": distance, "parent": parent},
            "seed": args.seed,
            "scale": SCALE,
        }
        with args.write.open("x", encoding="utf-8") as out:
            json.dump(data, out, separators=(",", ":"))
            out.write("\n")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
