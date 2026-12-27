"""Finite examples for the combinatorial steps of the proof. Python 3.10+."""
from collections import deque
from itertools import combinations_with_replacement, product
from math import log

if not __debug__:
    raise SystemExit("Run without -O so that all assertions execute.")


def distances(adj):
    n = len(adj)
    result = []
    for root in range(n):
        dist = [n] * n
        dist[root] = 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if dist[v] == n:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        result.append(dist)
    return result


def bit(mask, index):
    return (mask >> index) & 1


def check_exits():
    # The possible families are empty, one singleton, or one empty row.
    # Each nondecreasing triple is equally likely.
    profiles = list(combinations_with_replacement(range(3), 2))
    joint = [(profiles.index(t[1:]), profiles.index(t[:-1]))
             for t in combinations_with_replacement(range(3), 3)]
    n, z = len(profiles), len(joint)
    mu = [sum(x == i for x, y in joint) for i in range(n)]
    nu = [sum(y == i for x, y in joint) for i in range(n)]
    direct = [(i, j) for i, x in enumerate(profiles)
              for j, y in enumerate(profiles)
              if i != j and all(a <= b for a, b in zip(x, y))]
    # Costs multiplied by z. One shift uses two arcs, delta = 1/4.
    edges = [(i, j, z) for i, j in direct]
    edges += [(i, n + i, 4 * mu[i]) for i in range(n)]
    edges += [(n + x, y, 4) for x, y in joint]
    closed = 0
    for mask in range(1 << n):
        if not any(bit(mask, i) and not bit(mask, j) for i, j in direct):
            closed += 1
            gap = sum((mu[i] - nu[i]) * bit(mask, i) for i in range(n))
            assert gap >= 0
            if 0 < mask < (1 << n) - 1:
                assert gap > 0
    for mask in range(1 << (2 * n)):
        def member(i):
            return bit(mask, i)

        cost = sum(c for i, j, c in edges if member(i) and not member(j))
        exits = sum(member(x) * (1 - member(n + x))
                    + member(n + x) * (1 - member(y)) for x, y in joint)
        start = sum(member(x) for x, _ in joint)
        end = sum(member(y) for _, y in joint)
        inside = sum(member(x) + member(n + x) for x, _ in joint)
        assert cost >= 4 * exits >= 4 * (start - end)
        assert inside <= 2 * (end + exits)
        assert 2 * z - inside <= 2 * (z - start + exits)
        assert not (0 < mask < (1 << (2 * n)) - 1) or cost > 0
    print(f"Exits: {n} profiles, {z} pairs, {closed} closed sets, "
          f"{1 << (2 * n)} vertex subsets")


def check_paths():
    # The four row families have the order of a two-bit Boolean lattice.
    families = [(), (frozenset("a"),), (frozenset("b"),), (frozenset(),)]
    for x, y in product(range(4), repeat=2):
        relation = all(any(t <= s for t in families[y]) for s in families[x])
        assert relation == (x & y == x)

    def sequences(length):
        for a, b in product(range(length + 1), repeat=2):
            yield tuple(int(i >= a) + 2 * int(i >= b) for i in range(length))

    def precedes(x, y):
        return all(a & b == a for a, b in zip(x, y))

    t = 8
    steps = 3
    profiles = list(sequences(t + 1))
    index = {x: i for i, x in enumerate(profiles)}
    n = len(profiles)
    full = [[] for _ in range(steps * n)]
    for i, x in enumerate(profiles):
        for j, y in enumerate(profiles):
            if i != j and precedes(x, y):
                full[i].append(j)
        for pos in range(steps - 1):
            full[pos * n + i].append((pos + 1) * n + i)
    kept = [nbrs.copy() for nbrs in full]
    removed = 0
    for joint in sequences(t + 2):
        x, y = joint[1:], joint[:-1]
        u, v = (steps - 1) * n + index[x], index[y]
        full[u].append(v)
        if all(x[j] == y[j] for j in range(0, t + 1, t // 4)):
            kept[u].append(v)
        else:
            removed += 1
    d, after = distances(full), distances(kept)
    assert max(map(max, d)) < n * steps
    far = 0
    for i, x in enumerate(profiles):
        assert index[(0,) + x[:-1]] in full[(steps - 1) * n + i]
        for j, y in enumerate(profiles):
            if x[0] & y[-1] != x[0]:
                far += 1
                assert d[i][j] >= (t + 1) * steps
            if after[i][j] < n * steps:
                assert precedes(x[:t + 1 - t // 4], y[t // 4:])
                assert d[i][j] <= t // 4 * steps + 1
    assert far > 0 and removed > 0
    weak = max(d[i][j] for i, j in product(range(n * steps), repeat=2)
               if max(after[i][j], after[j][i]) < n * steps)
    assert weak <= t // 4 * steps + 1 + 2 * steps
    print(f"Paths: {n} profiles, {far} obstructed pairs, "
          f"{removed} last arcs deleted, weak diameter {weak}")


def check_product():
    # A directed triangle with unequal costs, times each connected induced
    # subgraph of a square. Cube edge costs are 1/100 of the local volume.
    base = (2, 3, 4)
    count = scanned = 0
    for submask in range(1, 16):
        cube = [b for b in range(4) if bit(submask, b)]
        if len(cube) < 2:
            continue
        links = [(i, j) for i, x in enumerate(cube) for j, y in enumerate(cube)
                 if (x ^ y).bit_count() == 1]
        if len(links) < 2 * (len(cube) - 1):
            continue
        count += 1
        n = 3 * len(cube)
        arcs = [(3 * i + x, 3 * i + (x + 1) % 3, 100 * cost)
                for i in range(len(cube)) for x, cost in enumerate(base)]
        arcs += [(3 * i + x, 3 * j + x, cost)
                 for i, j in links for x, cost in enumerate(base)]
        total = sum(c for _, _, c in arcs)
        best = [[float("inf")] * 2 for _ in range(2)]
        for mask in range(1, (1 << n) - 1):
            scanned += 1
            vol = sum(c for u, _, c in arcs if bit(mask, u))
            out = sum(c for u, v, c in arcs if bit(mask, u) and not bit(mask, v))
            q = min(vol, total - vol) / total
            phi = -q * log(q)
            entropy = phi - (1 - q) * log(1 - q)
            mixed = int(any(((mask >> (3 * i)) & 7) not in (0, 7)
                            for i in range(len(cube))))
            for j, norm in enumerate((phi, entropy)):
                best[mixed][j] = min(best[mixed][j], out / (total * norm))
        for j in (0, 1):
            assert best[1][j] > best[0][j] + 1e-10
    assert count == 9
    print(f"Cube product: {count} subgraphs, {scanned} cuts, both objectives")


if __name__ == "__main__":
    check_exits()
    check_paths()
    check_product()
