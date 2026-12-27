"""Small cases of the lower bound (Section 8 of the paper), checked by trying every colouring.

example(r, k) is the digraph on r**k vertices built from r copies of example(r, k-1),
with all arcs from copy i to copy i+1 (mod r). example(r, 0) is one vertex.
The theorems do not depend on this program. They are proved in Lean (folder lean).
"""
from itertools import product


def example(r, k):
    n, arcs = 1, set()
    for _ in range(k):
        new = {(c * n + u, c * n + v) for c in range(r) for u, v in arcs}
        new |= {(c * n + u, (c + 1) % r * n + v) for c in range(r) for u in range(n) for v in range(n)}
        n, arcs = n * r, new
    return n, arcs


def distances(n, arcs):
    out = [[v for v in range(n) if (u, v) in arcs] for u in range(n)]
    dist = []
    for s in range(n):
        d, layer = {s: 0}, [s]
        while layer:
            nxt = []
            for u in layer:
                for v in out[u]:
                    if v not in d:
                        d[v] = d[u] + 1
                        nxt.append(v)
            layer = nxt
        dist.append(d)
    return dist


def girth(n, arcs):
    d = distances(n, arcs)
    return min(d[v][u] + 1 for u, v in arcs if u in d[v])


def acyclic(n, arcs, col, c):
    left = {v for v in range(n) if col[v] == c}
    while left:
        free = {v for v in left if not any((v, w) in arcs for w in left)}
        if not free:
            return False
        left -= free
    return True


def colourable(n, arcs, k):
    return next((col for col in product(range(k), repeat=n) if all(acyclic(n, arcs, col, c) for c in range(k))), None)


for r, k in ((2, 1), (3, 1), (5, 1), (2, 2), (3, 2), (2, 3)):
    n, arcs = example(r, k)
    assert n == r ** k and girth(n, arcs) == r
    assert colourable(n, arcs, k) is None, "k colours must fail"
    c = k + 1
    while colourable(n, arcs, c) is None:
        c += 1
    d = distances(n, arcs)
    # with k colours some class contains a cycle; its arcs u -> v have d(v,u) >= r-1
    assert all(d[v][u] >= r - 1 for u, v in arcs)
    print(f"r={r} k={k}: {n} vertices, shortest cycle {r}, {k} colours fail ({k ** n} colourings tried), {c} colours are enough")
print("OK")
