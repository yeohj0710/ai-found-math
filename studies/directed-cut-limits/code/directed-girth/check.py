"""Finite checks of the entropy, switching, phase and projection arguments."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial, log
from random import Random


def check_entropy():
    # The row and column laws are positive and nonuniform.
    a = (2, 3, 7)
    b = (1, 5, 9)
    count = 0

    def entropy(t):
        return -t * log(t) if t else 0.0

    def power(t, exponent):
        q = min(t, 1 - t)
        return q * (1 - log(q))**exponent if q else 0.0

    functions = [(e, lambda p, e=e: power(p, e)) for e in (0, .125, .5, .875, 1)]
    functions += [(1, lambda t: entropy(t) + entropy(1 - t)),
                  (1, lambda t: entropy(min(t, 1 - t))),
                  (0, lambda t: t * (1 - t))]
    for bits in product(range(2), repeat=9):
        row = [sum(b[j] * bits[3*i+j] for j in range(3))/sum(b) for i in range(3)]
        col = [sum(a[i] * bits[3*i+j] for i in range(3))/sum(a) for j in range(3)]
        p = sum(a[i]*b[j]*bits[3*i+j] for i in range(3)
                for j in range(3))/(sum(a)*sum(b))
        for exponent, f in functions:
            first = sum(u*f(t) for u, t in zip(a, row))/sum(a)
            other = sum(v*power(t, exponent) for v, t in zip(b, col))/sum(b)
            assert f(p) <= first + 8 * other + 1e-12
            count += 1
    return count


def matching(adj):
    """Match left indices into equally many right indices by augmenting paths."""
    mates = {}

    def augment(i, seen):
        for v in adj[i]:
            if v not in seen:
                seen.add(v)
                if v not in mates or augment(mates[v], seen):
                    mates[v] = i
                    return True
        return False

    for i in range(len(adj)):
        assert augment(i, set())
    return tuple(v for v, i in sorted(mates.items(), key=lambda p: p[1]))


def partial(wires, j):
    if len(wires) < 2:
        return [()] * (2*j)
    assert len(wires) <= 2**j
    pairs = tuple(zip(wires[::2], wires[1::2]))
    middle = [a+b for a, b in zip(partial(wires[::2], j-1), partial(wires[1::2], j-1))]
    return [pairs] + middle + [pairs]


@lru_cache(None)
def network(h, j):
    """Build simple levels, then fix vertex-disjoint tracks through all of them."""
    assert h >= 4
    wires = range(2*h)
    stages = []
    for pairs in partial(wires, j):
        unmatched = sorted(set(wires) - {i for pair in pairs for i in pair})
        pairs += tuple(zip(unmatched[::2], unmatched[1::2]))
        if stages:
            bad = set(stages[-1] + pairs)
            new = matching([[v for v in range(h, 2*h) if (i, v) not in bad] for i in range(h)])
            stages.append(tuple(enumerate(new)))
        stages.append(pairs)
    assert len(stages) == 4*j-1
    tracks = list(range(h))
    edges = []
    for k, stage in enumerate(stages):
        owner = {v: i for i, pair in enumerate(stage) for v in pair}
        assert set(owner) == set(wires) and len(stage) == h
        if k:
            step = [(previous[v], owner[v]) for v in wires]
            assert len(set(step)) == 2*h
            mates = matching([[b for a, b in step if a == i] for i in range(h)])
            tracks = [mates[x] for x in tracks]
            edges.extend((h*(k-1)+a, h*k+b) for a, b in step)
        previous = owner
    assert sorted(tracks) == list(range(h))
    return stages, edges, tracks


def check_switches():
    stages, _, _ = network(4, 3)
    orders = {tuple(range(8))}
    for stage in stages:
        for i, j in stage:
            more = set()
            for order in orders:
                t = list(order)
                t[i], t[j] = t[j], t[i]
                more.add(tuple(t))
            orders.update(more)
    assert len(orders) == factorial(8)
    return len(orders)


def check_phase():
    # A weighted directed triangle and a uniform unit subcirculation.
    w = 4
    costs = (1, 2, 3)
    arcs = [(x*w+i, ((x+1) % 3)*w+(i+d) % w, costs[x])
            for x in range(3) for i in range(w) for d in (1, 2)]
    for bits in product(range(2), repeat=3*w):
        selected = [sum(bits[i:i+w]) for i in range(0, 3*w, w)]
        projected = sum(c * max(selected[x]-selected[(x+1) % 3], 0)
                        for x, c in enumerate(costs))
        exits = sum(c for u, v, c in arcs if bits[u] > bits[v])
        cross = sum(bits[u] != bits[v] for u, v, _ in arcs)
        mixed = sum(0 < q < w for q in selected)
        assert exits >= 2*projected
        assert 2*mixed <= cross <= 2*exits
    return 2**(3*w)


def build(cost):
    """Four old vertices form a directed cycle with the given arc costs."""
    w, s, m = 3, 6, 2
    total = sum(cost)
    # Exact ceiling of 4 log_2(total).
    j = (total**4 - 1).bit_length()
    levels = 4*j - 1
    first, last, inp, out = {}, {}, {}, {}
    owner, edges, ext = [], [], []
    layer = []
    widths = [2*s*max(cost[x-1], cost[x]) for x in range(4)]
    for b, x, i in product(range(4), range(4), range(w)):
        k = (b, x, i)
        h = widths[x]
        start = len(owner)
        owner.extend([k]*(levels*h))
        layer.extend([b]*(levels*h))
        stages, template, tracks = network(h, j)
        assert len(stages) == levels and 2*h <= total**4
        edges.extend((start+u, start+v) for u, v in template)
        first[k] = list(range(start, start+h))
        last[k] = [start+(levels-1)*h+r for r in tracks]

        def roots(leaves, incoming):
            n = cost[x-1] if incoming else cost[x]
            labels = list(product((1, 2), range(n), range(s)))

            def key(label):
                d, c, r = label
                pos = (r-int(incoming)) % s
                if c == 0 and pos < m:
                    return (0, pos, d, c)
                return (1, pos, d, c)

            labels.sort(key=key)
            groups = [[u] for u in leaves[:len(labels)]]
            for a, u in enumerate(leaves[len(labels):]):
                groups[2*m+a % (len(labels)-2*m)].append(u)
            mapping = {}
            for label, nodes in zip(labels, groups):
                if key(label)[0] == 0:
                    assert len(nodes) == 1
                while len(nodes) > 1:
                    a, c = nodes.pop(), nodes.pop()
                    parent = len(owner)
                    owner.append(k)
                    layer.append(b)
                    nodes.append(parent)
                    for child in (a, c):
                        edges.append((parent, child) if incoming else (child, parent))
                mapping[label] = nodes[0]
            return mapping

        inp[k] = roots(first[k], True)
        out[k] = roots(last[k], False)

    for (b, x, i), roots_out in out.items():
        for (d, c, r), u in roots_out.items():
            for shift in (0, 1):
                dest = b ^ (1 << r) if shift and c == 0 and r < m else b
                key = (dest, (x+1) % 4, (i+d) % w)
                v = inp[key][d, c, (r+shift) % s]
                assert owner[v] == key
                ext.append((u, v, i+d >= w, not shift))
    arcs = edges + [(u, v) for u, v, _, _ in ext]
    order = len(owner)
    assert all(u != v for u, v in arcs) and len(set(arcs)) == len(arcs)
    adj = [[] for _ in owner]
    rev = [[] for _ in owner]
    for u, v in arcs:
        adj[u].append(v)
        rev[v].append(u)
    balanced = len(set(cost)) == 1
    expected = {2} if balanced else {1, 2}
    assert set(map(len, adj)) == set(map(len, rev)) == expected
    assert sum(int(wrap) for _, _, wrap, _ in ext) == 6*s*total*2**m

    # Kahn's algorithm on the arcs not wrapping in phase.
    rest = [[] for _ in owner]
    degrees = [0]*order
    for u, v in edges + [(a, b) for a, b, wrap, _ in ext if not wrap]:
        rest[u].append(v)
        degrees[v] += 1
    ready = [i for i, d in enumerate(degrees) if d == 0]
    done = 0
    while ready:
        u = ready.pop()
        done += 1
        for v in rest[u]:
            degrees[v] -= 1
            if degrees[v] == 0:
                ready.append(v)
    assert done == order

    # Within each layer, every vertex is reachable in both directions.
    for b in range(4):
        for graph in (adj, rev):
            start = layer.index(b)
            reached = {start}
            stack = [start]
            while stack:
                for v in graph[stack.pop()]:
                    if layer[v] == b and v not in reached:
                        reached.add(v)
                        stack.append(v)
            assert len(reached) == layer.count(b)
    demand = Counter((layer[u], layer[v]) for u, v, _, _ in ext if layer[u] != layer[v])
    assert demand == Counter({(b, b ^ (1 << r)): 2*w*len(cost)
                              for b in range(4) for r in range(m)})
    rng = Random(37)
    tested = 0

    def check_cut(chosen):
        nonlocal tested
        projected = {}
        errors = [0]*4
        for k in first:
            included = sum(chosen[t] for t in first[k])
            missing = len(last[k])-sum(chosen[t] for t in last[k])
            projected[k] = int(included >= missing)
            if projected[k]:
                errors[k[0]] += sum(1-chosen[t] for t in out[k].values())
            else:
                errors[k[0]] += sum(chosen[t] for t in inp[k].values())
        inside, outside = [0]*4, 0
        for u, v in arcs:
            if chosen[u] and not chosen[v]:
                if layer[u] == layer[v]:
                    inside[layer[u]] += 1
                else:
                    outside += 1
        straight, changed = [0]*4, 0
        for u, v, _, direct in ext:
            a, b = owner[u], owner[v]
            if direct:
                straight[a[0]] += projected[a] > projected[b]
            if a[0] != b[0]:
                changed += projected[a] > projected[(b[0], a[1], a[2])]
        assert all(inside[b] >= max(straight[b], errors[b]) for b in range(4))
        assert 2*s*(sum(inside)+outside-changed) >= (s-2*m)*sum(inside)
        tested += 1

    for mask in range(16):
        check_cut([(mask >> b) & 1 for b in layer])
    for _ in range(12):
        f = {k: rng.randrange(2) for k in first}
        cut = [f[k] for k in owner]
        check_cut(cut)
        for u in rng.sample(range(order), 32):
            cut[u] ^= 1
        check_cut(cut)
        check_cut([rng.randrange(2) for _ in owner])
    return order, len(arcs), tested


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O so the assertions are active.")
    print("Independent bit inequalities:", check_entropy())
    print("Permutations on eight wires:", check_switches())
    print("Cyclic coordinate cuts:", check_phase())
    for costs in ((1, 1, 1, 1), (1, 1, 1, 2)):
        n, v, checks = build(costs)
        print("Cycle costs", costs, "vertices", n, "arcs", v, "cuts", checks)
    print("All checks passed.")


if __name__ == "__main__":
    main()
