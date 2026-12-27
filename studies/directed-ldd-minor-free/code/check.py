"""Finite checks for the directed path-separator argument. Python 3.10+."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations
from math import inf
from random import Random

counts = Counter()


def distances(vertices, arcs):
    """All sources, with the shortest walk of fewest hops used for ties."""
    adj = defaultdict(list)
    for u, v, w in arcs:
        if u in vertices and v in vertices:
            adj[u].append((v, w))
    d, parents = {}, {}
    for s in sorted(vertices):
        best = {s: (0, 0)}
        queue = [(0, 0, s)]
        parent = {s: None}
        while queue:
            cost, h, u = heappop(queue)
            if (cost, h) != best[u]:
                continue
            for v, w in adj[u]:
                key = (cost + w, h + 1)
                if key < best.get(v, (inf, inf)):
                    best[v] = key
                    parent[v] = u
                    heappush(queue, (*key, v))
        parents[s] = parent
        d[s] = {v: best.get(v, (inf, inf))[0] for v in vertices}
    return d, parents


def components(vertices, arcs, undirected=False):
    """Topologically ordered SCCs or the weak components, independently of distances."""
    adj = defaultdict(list)
    for u, v, _ in arcs:
        if u in vertices and v in vertices:
            adj[u].append(v)
            if undirected:
                adj[v].append(u)
    reach = {}
    for s in vertices:
        seen = {s}
        queue = [s]
        for u in queue:
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        reach[s] = seen
    left = set(vertices)
    while left:
        u = min(left, key=lambda x: (-len(reach[x]), x))
        group = frozenset(v for v in reach[u] if u in reach[v])
        assert group <= left
        yield group
        left -= group


def separator_paths(c, arcs, parent, mass, total):
    """Try unions of at most three paths from the prescribed root."""
    paths = []
    for u in sorted(c):
        path = []
        while u is not None:
            path.append(u)
            u = parent[u]
        paths.append(tuple(reversed(path)))
    # Larger unions first so small examples also exercise path tests.
    for k in range(min(3, len(c)), 0, -1):
        for pp in combinations(paths, k):
            rem = c.difference(*pp)
            if all(2 * mass(part) <= total
                   for part in components(rem, arcs, undirected=True)):
                return pp
    raise AssertionError("No separator in the test family")


def alternative(h, arcs, r, weights, apices=()):
    """Verify the weighted transfer for a supplied first set and a planar remainder."""
    def mass(s):
        return sum(weights[v] for v in s)

    total = mass(h)
    assert total > 0
    a, b = len(apices), 3
    quota = Fraction(total, 2 * a + 8 * b + 8)
    d, _ = distances(h, arcs)
    assert max(d[x][y] for x in h for y in h) < inf
    eligible = set(h)

    def center(z, reason):
        assert mass(x for x in h if d[x][z] <= 4 * r) >= quota
        assert mass(y for y in h if d[z][y] <= 4 * r) >= quota
        counts[reason] += 1
        return "center", z, d

    def split(p, q, reason):
        assert min(mass(p), mass(q)) >= quota
        assert min(d[x][y] for x in p for y in q) >= r
        counts[reason] += 1
        return "split", frozenset(p), d

    def topological(parts):
        assert mass(eligible) >= Fraction(total, 2) + 2 * quota
        assert eligible <= set().union(*parts)
        pre = set()
        for part in parts:
            assert 2 * mass(part) <= total
            pre.update(part & eligible)
            if mass(pre) >= quota:
                return split(eligible - pre, pre, "topological")
        raise AssertionError("Missing prefix")

    def check_avoidance(blocked):
        # A short walk meeting v exists iff the sum of the independent minima is small.
        assert eligible
        for v in blocked:
            assert (min(d[x][v] for x in eligible) +
                    min(d[v][y] for y in eligible)) >= r

    for z in apices:
        left = {x for x in h if d[x][z] < r}
        right = {x for x in h if d[z][x] < r}
        if min(mass(left), mass(right)) >= quota:
            return center(z, "apex center")
        eligible -= min((left, right), key=mass)
    check_avoidance(apices)
    parts = list(components(h.difference(apices), arcs))
    heavy = [c for c in parts if 2 * mass(c) > total]
    if not heavy:
        return topological(parts)
    c, = heavy
    i = parts.index(c)
    pre = set().union(*parts[:i]) & eligible
    post = set().union(*parts[i+1:]) & eligible
    if mass(pre) >= quota:
        return split(eligible & c, pre, "before heavy")
    if mass(post) >= quota:
        return split(post, eligible & c, "after heavy")
    eligible &= c
    dc, parents = distances(c, arcs)
    pp = separator_paths(c, arcs, parents[min(c)], mass, total)
    blocked = set(apices)
    for path in pp:
        f = dc[path[0]]
        for i, x in enumerate(path):
            for y in path[i:]:
                assert dc[x][y] == f[y] - f[x]
        level = next(t for t in sorted({f[v] for v in eligible})
                     if mass(x for x in eligible if f[x] <= t) >= quota)
        lo = {x for x in eligible if f[x] <= level}
        hi = {x for x in eligible if f[x] >= level + r}
        if mass(hi) >= quota:
            return split(lo, hi, "quantile")
        eligible = {v for v in eligible if level <= f[v] < level + r}
        short = [p for p in path if level - r < f[p] < level + 2 * r]
        left = set()
        right = set()
        for i, p in enumerate(short):
            more = {v for v in eligible if dc[v][p] < r}
            if mass(left | more) >= quota:
                right = {v for v in eligible if min(dc[y][v] for y in short[i:]) < r}
                if mass(right) >= quota:
                    return center(p, "path center")
                break
            left |= more
        eligible -= left | right
        blocked.update(path)
        check_avoidance(blocked)
        counts["path exclusions"] += 1
    return topological(list(components(c - blocked, arcs)))


def check_sampler(n, arcs, r):
    """Integrate the uniform decisions exactly for integer lengths and D = 12r."""
    assert r >= 1 and all(w >= 0 and isinstance(w, int) for _, _, w in arcs)
    full = frozenset(range(n))
    original = distances(full, arcs)[0]
    weights = [1] * n

    @lru_cache(None)
    def recurse(h):
        if len(h) < 2:
            return {}
        parts = list(components(h, arcs))
        if len(parts) != 1:
            return {e: p for part in parts for e, p in recurse(part).items()}
        kind, obj, d = alternative(h, arcs, r, weights)
        if kind == "split":
            ds = {x: min(d[z][x] for z in obj) for x in h}
            start, end, events = 0, r, set(ds.values())
        else:
            start, end = 4 * r, 6 * r
            events = {d[x][obj] for x in h} | {d[obj][x] for x in h}
        thresholds = sorted({start, end} | {x for x in events if start < x < end})
        local = defaultdict(Fraction)
        overall = defaultdict(Fraction)
        for t, t2 in zip(thresholds, thresholds[1:]):
            prob = Fraction(t2 - t, end - start)
            classes = defaultdict(set)
            if kind == "split":
                out = {x for x in h if ds[x] <= t}
                inside = set()
            else:
                out = {x for x in h if d[obj][x] <= t}
                inside = {x for x in h if d[x][obj] <= t}
            for x in h:
                classes[x in out, x in inside].add(x)
            cut = {j for j, (u, v, _) in enumerate(arcs)
                   if u in h and v in h and
                   ((u in out and v not in out) or (u not in inside and v in inside))}
            for e in cut:
                local[e] += prob
                overall[e] += prob
            for group in components(h, [e for j, e in enumerate(arcs) if j not in cut]):
                assert len({(x in out, x in inside) for x in group}) == 1
            for key, group in classes.items():
                if key == (True, True):
                    assert all(original[x][y] <= 12 * r for x in group for y in group)
                    continue
                assert 32 * len(group) <= 31 * len(h)
                for e, q in recurse(frozenset(group)).items():
                    overall[e] += prob * q
            counts["radius intervals"] += 1
        for e, probability in local.items():
            assert probability <= Fraction(arcs[e][2], r)
        return dict(overall)

    marginals = recurse(full)
    # A purely integer upper bound on the number of active levels.
    size, depth = n, 0
    while size > 1:
        depth += 1
        size = (31 * size) // 32
    for e, p in marginals.items():
        assert 0 <= p <= min(1, Fraction(depth * arcs[e][2], r))
    counts["sampler instances"] += 1


def run():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for n in range(1, 5):
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
        for mask in range(1 << len(pairs)):
            arcs = [(u, v, (mask * 3 + 7 * u + 13 * v) % 23)
                    for i, (u, v) in enumerate(pairs) if mask & (1 << i)]
            check_sampler(n, arcs, 1 + mask % 5)

    rng = Random(87831)
    for n in (8, 19, 41, 73):
        cycle = [(x, (x + 1) % n, 1) for x in range(n)]
        wheel = cycle + [(0, x, 2 + x % 5) for x in range(1, n)]
        for edges in (cycle, wheel):
            arcs = edges + [(x, x, 0) for x in range(n)]
            arcs += [(v, u, rng.randrange(12)) for u, v, _ in edges]
            arcs += [(u, v, w + 1) for u, v, w in edges[::4]]
            for r in (1, 3, 7):
                check_sampler(n, arcs, r)
        # Use vertices with zero mass as well as a supplied apex.
        for arcs in (cycle, wheel):
            for r in (1, 4, 12):
                for apices in ((), (0,)):
                    w = [rng.randrange(4) for _ in range(n)]
                    alternative(frozenset(range(n)), arcs, r, w, apices)
                    counts["weighted instances"] += 1

    # On deleting vertex 0 the heavy component can have earlier or later SCCs.
    n = 71
    ring = [(i, i % 50 + 1, 1) for i in range(1, 51)]
    tail = [(i, i + 1, 1) for i in range(51, 70)]
    joined = ring + tail + [(1, 51, 1), (70, 0, 1), (0, 1, 1)]
    for arcs in (joined, [(v, u, w) for u, v, w in joined]):
        alternative(frozenset(range(n)), arcs, 1, [1] * n, (0,))
        counts["weighted instances"] += 1
    # A star with one-way zero-length spokes and a long return.
    n = 61
    star = [(0, v, 0) for v in range(1, n)] + [(v, 0, 7) for v in range(1, n)]
    alternative(frozenset(range(n)), star, 2, [1] * n)
    counts["weighted instances"] += 1
    for name in ("path center", "apex center", "path exclusions", "quantile",
                 "topological", "before heavy", "after heavy"):
        assert counts[name], name
    print("PASS")
    for name, number in sorted(counts.items()):
        print(name, number)


if __name__ == "__main__":
    run()
