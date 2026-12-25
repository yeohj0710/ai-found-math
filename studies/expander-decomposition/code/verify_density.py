"""Exact finite checks for the companion paper. Run with Python 3.10+, assertions on.
Toy bin thresholds and arbitrary intermediate partitions stress the accounting.
This does not implement the cited base algorithm or test its asymptotic time.
"""
import collections
import itertools
import json
import math
import random

count = collections.Counter()
rng = random.Random(227341)


def masks(n):
    # Fix the last vertex on the right, since the objective is symmetric.
    return range(1 << (n-1))


def bit(mask, i):
    return mask >> i & 1


def mass(w, mask):
    return sum(d for i, d in enumerate(w) if bit(mask, i))


def degrees(n, edges):
    w = [0]*n
    for u, v, t in edges:
        w[u] += t
        w[v] += t
    return w


def cut(edges, mask):
    return sum(t for u, v, t in edges if bit(mask, u) != bit(mask, v))


def cross(edges, labels):
    return sum(t for u, v, t in edges if labels[u] != labels[v])


def minorities(w, labels, mask):
    table = {}
    for v, (d, label) in enumerate(zip(w, labels)):
        table.setdefault(label, [0, 0])[bit(mask, v)] += d
    return sum(min(a, b) for a, b in table.values())


def cube_pairs(b):
    return [(i, i ^ (1 << j)) for i in range(b)
            for j in range(b.bit_length()-1) if not bit(i, j)]


def cube_checks():
    # xi gives the exact number of vertices in the cut inside bin i.
    for sizes in [(s,) for s in (2, 3, 5, 8)] + [
            (2, 8), (4, 5), (2, 3, 4, 8), (2, 2, 2, 2, 2, 2, 2, 2),
            (2, 3, 4, 2, 3, 2, 5, 3)]:
        arcs = cube_pairs(len(sizes))
        for x in itertools.product(*(range(s+1) for s in sizes)):
            y = [a-b for a, b in zip(sizes, x)]
            minority = min(sum(x), sum(y))
            cliques = sum(a*b for a, b in zip(x, y))
            across = sum(x[i]*y[j] + x[j]*y[i] for i, j in arcs)
            labels = [a > b for a, b in zip(x, y)]
            q = min(sum(labels), len(labels)-sum(labels))
            boundary = sum(labels[i] != labels[j] for i, j in arcs)
            assert boundary >= q and across >= boundary
            assert minority <= cliques + 8*q
            assert minority <= 32*(cliques + across)
            count["cube_cut_profiles"] += 1


def color(n, sets, b, r=4):
    # Scale the normalized moments by the common integer P**(2r).
    orders = range(2*r+1)
    moments = [[int(j == 0) for j in orders]]
    for _ in range(n):
        prev = moments[-1]
        moments.append([sum(math.comb(j, k)*prev[k] for k in range(j, -1, -2))
                        for j in orders])
    def moment(k, value):
        return sum(math.comb(2*r, i) * (value**(2*r-i)) * moments[k][i]
                   for i in range(0, 2*r+1, 2))
    bins = [set(range(n))]
    P = 1 << n.bit_length()
    for _ in range(b.bit_length()-1):
        new = []
        for B in bins:
            active = [sorted(B & S) for S in sets if B & S]
            rem = [len(a) for a in active]
            scale = [(P//(1 << (h.bit_length()-1)))**(2*r) for h in rem]
            fixed = [0]*len(rem)
            children = [set(), set()]
            for v in sorted(B):
                idx = [i for i, a in enumerate(active) if v in a]
                prev = sum(scale[i]*moment(rem[i], fixed[i]) for i in idx)
                costs = [sum(scale[i]*moment(rem[i]-1, fixed[i]+s) for i in idx)
                         for s in (-1, 1)]
                assert sum(costs) == 2*prev and min(costs) <= prev
                choice = int(costs[1] < costs[0])
                children[choice].add(v)
                for i in idx:
                    fixed[i] += 2*choice-1
                    rem[i] -= 1
                count["conditional_sign_choices"] += 1
            assert not any(rem)
            new.extend(children)
        bins = new
    return bins


def neighborhood(n, pairs, Q=2):
    near = [set() for _ in range(n)]
    for u, v in pairs:
        near[u].add(v)
        near[v].add(u)
    w = list(map(len, near))
    D = 1 << (min(w).bit_length()-1)
    assert D >= Q
    ell = (4*(n+len(pairs))-1).bit_length()
    lam = 8*Q*(ell+1)
    H = []
    groups = collections.defaultdict(list)
    for t in sorted({1 << (d.bit_length()-1) for d in w}):
        centers = [u for u in range(n) if t <= w[u] < 2*t]
        b = t//Q
        bins = color(n, [near[u] for u in centers]+[set(range(n))], b)
        assert all(n <= 2*b*len(B) <= 4*n for B in bins)
        for u in centers:
            h = [B & near[u] for B in bins]
            assert all(Q <= 2*len(B) <= 8*Q for B in h)
            for i, j in [(i, i) for i in range(b)]+cube_pairs(b):
                es = (itertools.combinations(sorted(h[i]), 2) if i == j else
                      itertools.product(sorted(h[i]), sorted(h[j])))
                for x, y in es:
                    groups[t, i, j].append((min(x, y), max(x, y)))
                    H.append((x, y, 1))
    copies = collections.Counter()
    for (t, i, j), es in groups.items():
        verts = set(itertools.chain.from_iterable(es))
        assert len(verts)*(t//Q) <= 4*n
        copies.update((v, t) for v in verts)
        count["bin_pair_groups"] += 1
    assert all(v <= (t//Q).bit_length() for (_, t), v in copies.items())
    dH = degrees(n, H)
    assert all(x <= y <= lam*x for x, y in zip(w, dH))
    F = [(u, v, 1) for u, v in pairs]
    def coalesce(edges):
        return [(u, v, a) for (u, v), a in
                collections.Counter((min(u,v), max(u,v)) for u,v,_ in edges).items()]
    packed = coalesce(H)
    for S in masks(n):
        minority = sum(min(s, w[u]-s) for u, s in enumerate(
            sum(bit(S, v) for v in nb) for nb in near))
        h, f = cut(packed, S), cut(F, S)
        assert minority <= 32*h and h <= lam*minority <= 2*lam*f
        if 2*S.bit_count() <= D:
            assert 32*h >= mass(w, S)
            count["tiny_side_checks"] += 1
        if 2*(n-S.bit_count()) <= D:
            assert 32*h >= sum(w)-mass(w, S)
            count["tiny_side_checks"] += 1
        count["neighborhood_cuts"] += 1
    count["cores"] += 1
    return packed


def test_cores():
    for n in range(4, 13):
        pairs = list(itertools.combinations(range(n), 2))
        for Q in (2, 4):
            if n-1 >= Q:
                neighborhood(n, pairs, Q)
        if n % 2 == 0:
            bip = [(u, v) for u, v in pairs if u < n//2 <= v]
            H = neighborhood(n, bip)
            S = (1 << (n//2))-1
            assert cut(H, S) == 0 and len(bip) == n*n//4
            count["bipartite_obstructions"] += 1
        if n >= 6:
            neighborhood(n, [(u, v) for u, v in pairs if (v-u) % n in (1, 2, n-1, n-2)])
        for _ in range(3):
            # Include a cycle to rule out leaves.
            es = [(u, v) for u, v in pairs if v-u in (1, n-1) or rng.random() < .6]
            neighborhood(n, es)

def rand_labels(n):
    size = rng.randint(1, min(n, 4))
    return [rng.randrange(size) for _ in range(n)]


def merge(n, E, w):
    layers = []
    star = []
    hubs = []
    next_id = n
    for j in range(max((t.bit_length() for _, _, t in E), default=0)):
        A = [(u, v, 1) for u, v, t in E if bit(t, j)]
        if not A:
            continue
        p = rand_labels(n)
        d = degrees(n, A)
        factors = {}
        for v in range(n):
            if not d[v]:
                continue
            if p[v] not in factors:
                factors[p[v]] = next_id
                next_id += 1
            star.append((v, factors[p[v]], d[v] << j))
        layers.append((j, A, p, d))
    for i, v in enumerate(degrees(n, E)):
        if w[i] > v:
            star.append((i, next_id, w[i]-v))
            next_id += 1
    sw = degrees(next_id, star)
    assert sw[:n] == w and sum(sw) == 2*sum(w)
    labels = rand_labels(next_id)
    assert cross(E, labels) <= sum(cross(A, p) << j for j, A, p, _ in layers)+cross(star, labels)
    for S in masks(n):
        nets = [0]*next_id
        for v, hub, t in star:
            nets[hub] += t*(2*bit(S, v)-1)
        T = S | sum(1 << i for i in range(n, next_id) if nets[i] > 0)
        assert cut(star, T) == sum(minorities(d, p, S) << j for j, _, p, d in layers)
        assert cut(E, S) == sum(cut(A, S) << j for j, A, _, _ in layers)
        assert minorities(w, labels, S) <= minorities(sw, labels, T)
        count["merger_cuts"] += 1


def lift(n, E, w):
    tags = rand_labels(n)
    kept = [i for i in range(n) if rng.random() < .8]
    if not kept:
        kept = [0]
    blocks = [sorted(group) for _, group in itertools.groupby(
        sorted(kept, key=tags.__getitem__), key=tags.__getitem__)]
    bid = {i: j for j, B in enumerate(blocks) for i in B}
    W = [sum(w[i] for i in B) for B in blocks]
    edges = [(bid[u], bid[v], t) for u, v, t in E if u in bid and v in bid and bid[u] != bid[v]]
    p = rand_labels(len(blocks))
    labels = [p[bid[i]] if i in bid else n+i for i in range(n)]
    assert cross(E, labels) <= cross(edges, p) + sum(w)-sum(W)
    for S in masks(n):
        T, e0 = 0, 0
        for j, B in enumerate(blocks):
            a = sum(w[i] for i in B if bit(S, i))
            e0 += min(a, W[j]-a)
            T |= int(2*a > W[j]) << j
        assert cut(edges, T) <= cut(E, S)+e0
        assert abs(minorities(w, labels, S) - minorities(W, p, T)) <= e0
        count["quotient_cuts"] += 1


def base(n, E, w):
    # A coarse integral scale tests floor loss even at small graph sizes.
    z = rng.randint(1, 12)
    leaves = []
    graph = []
    parent = list(range(n))
    for v, d in enumerate(w):
        L = list(range(len(parent), len(parent)+(d+z-1)//z))
        leaves.append(L)
        parent.extend([v]*len(L))
        graph.extend((v, q, 1) for q in L)
    free = [A.copy() for A in leaves]
    for u, v, t in E:
        for _ in range(t//z):
            graph.append((free[u].pop(), free[v].pop(), 1))
    assert len(set((min(i,j), max(i,j)) for i,j,_ in graph)) == len(graph)
    lab = rand_labels(len(parent))
    for q in range(n, len(parent)):
        if rng.random() < .38:
            lab[q] = lab[parent[q]]
    C = cross(graph, lab)
    bad = {i for i in range(n) if 2*sum(lab[k] == lab[i] for k in leaves[i]) < len(leaves[i])}
    res = [lab[i] if i not in bad else -i-1 for i in range(n)]
    assert sum(w[i] for i in bad) <= 2*z*C
    assert cross(E, res) <= 4*z*C + z*len(E)
    induced = degrees(len(parent), [e for e in graph if lab[e[0]] == lab[e[1]]])
    for S in masks(n):
        T = sum(bit(S, j) << k for k, j in enumerate(parent))
        assert z*cut(graph, T) <= cut(E, S)
        assert minorities(w, res, S) <= 2*z*minorities(induced, lab, T)
        count["rounded_star_cuts"] += 1
    count["bad_centers"] += len(bad)


def main():
    cube_checks()
    test_cores()
    for n in range(3, 10):
        for _ in range(25):
            E = [(u, v, rng.randint(1, 26)) for u, v in itertools.combinations(range(n), 2)
                 if rng.random() < .48]
            w = [v + rng.randint(0, 9) for v in degrees(n, E)]
            merge(n, E, w)
            lift(n, E, w)
            base(n, E, w)
            count["weighted_instances"] += 1
    print(json.dumps({"seed": 227341, "checks": dict(count),
                      "limits": "Toy parameters, arbitrary labels. No call to Chuzhoy's algorithm."},
                     indent=2))


if __name__ == "__main__":
    main()
