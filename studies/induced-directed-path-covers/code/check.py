"""Finite checks for induced directed path covers. Python 3.10+, standard library.

The verifier builds L blocks, checks local inequalities, and uses three
copies of that group in a shortest-failing-walk test. It does not allocate
the full repetition count of Theorem 1. Arithmetic for lengths is integral.
"""
import argparse
from collections import Counter
from fractions import Fraction
from heapq import heappush, heappop
from itertools import product
from random import Random

INF = float("inf")
stats = Counter()


def log_floor(x):
    return x.bit_length() - 1


def ceil_fraction(x):
    return (x.numerator + x.denominator - 1) // x.denominator


def distances(vertices, edges):
    d = {u: {v: 0 if u == v else INF for v in vertices} for u in vertices}
    for u, v, w in edges:
        if u in vertices and v in vertices and w < d[u][v]:
            d[u][v] = w
    for k in vertices:
        for u in vertices:
            for v in vertices:
                d[u][v] = min(d[u][v], d[u][k] + d[k][v])
    return d


def settings(n, pairs):
    vol = [1] * n
    for u, v in set(pairs):
        if u != v:
            vol[u] += 1
            vol[v] += 1
    L = (2 * sum(vol) - 1).bit_length()
    J = L.bit_length()
    return vol, L, J, 288 * L * J


def run(n, original, D, central_entry=False, high_price=()):
    vol, L, J, H = settings(n, [(u, v) for u, v, _ in original])
    h, R, U = n, H * n, (1 << 22) * L * J * n
    edges = [(u, v, min(U + 1, U * w // D)) for u, v, w in original]
    V = frozenset(range(n))
    price = [1] * n
    for v in high_price:
        price[v] = 10000
    initial = price[:]
    metric = {}
    leaves = []

    def volume(S):
        return sum(vol[v] for v in S)

    def cost(S):
        return sum(price[v] for v in S)

    def dist(S):
        if S not in metric:
            metric[S] = distances(S, edges)
        return metric[S]

    def leaf(S):
        assert S and all(dist(S)[u][v] <= U - n for u in S for v in S)
        orig = distances(S, original)
        assert all(orig[u][v] <= D for u in S for v in S)
        for v in S:
            price[v] *= 2
        return [S]

    def extract(A, Z, M):
        if not A:
            return []
        for v in Z:
            price[v] *= M
        left = call(A)
        for v in Z:
            assert price[v] % M == 0
            price[v] //= M
        return left

    def ordinary(S):
        if len(S) == 1:
            return leaf(S)
        z = min(S)
        s = volume(S)
        p = cost(S)
        d = dist(S)
        for inbound in (False, True):
            t = {v: d[v][z] if inbound else d[z][v] for v in S}
            # No first success needs to be tested after the first pair of
            # equal balls. Test all consecutive steps up to that point.
            X = frozenset(v for v in S if t[v] == 0)
            for a in range(1, H + 1):
                Y = frozenset(v for v in S if t[v] <= a * h)
                if 4 * volume(Y) > 3 * s:
                    break
                j = 1 + log_floor(s // volume(Y))
                Z = Y - X
                if 48 * L * cost(Z) * s <= j * cost(Y) * s + volume(X) * p:
                    stats["ordinary_splits"] += 1
                    stats["ordinary_overlap"] += len(Z)
                    A = extract(Y, Z, 3)
                    B = call(S - X)
                    return A + B if inbound else B + A
                assert Z
                X = Y
            assert 4 * volume(frozenset(v for v in S if t[v] <= R)) > 3 * s
        stats["central_calls"] += 1
        K = frozenset(v for v in S if d[z][v] + d[v][z] <= 2 * R)
        assert 2 * volume(K) > s
        return central(S, K, 1, 4 * R)

    def call(S):
        p = cost(S)
        result = ordinary(S)
        # Verify (3) by a rational lower bound for log2(s).
        ell = log_floor(volume(S) ** 64)
        assert (cost(S) - 2 * p) * L * 64 <= ell * p
        return result

    def central(S, K, i, diameter):
        assert all(dist(K)[u][v] <= diameter for u in K for v in K)
        if K == S:
            return leaf(S)
        assert i <= L
        stats["central_steps"] += 1
        d = dist(S)
        x = {v: min(d[u][v] for u in K) for v in S}
        y = {v: min(d[v][u] for u in K) for v in S}
        eta = Fraction((i + 3) ** 2, 16 * L)
        eta2 = Fraction((i + 4) ** 2, 16 * L)
        B = ceil_fraction(3 + eta2)
        a = 256 * h * (1 + ceil_fraction(1 / eta))
        pending = S - K
        choices = []
        for k in (1, 8, 64, 512):
            interval = frozenset(v for v in pending
                                 if k * a < 2 * max(x[v], y[v]) <= 2 * (k + 2) * a)
            if 2 * volume(interval) > volume(pending):
                continue
            vals = {k * a}
            for v in S:
                for r in (x[v], y[v], x[v] - h, y[v] - h, x[v] + y[v] - h):
                    if k * a <= r < (k + 1) * a:
                        vals.add(r)
            for r in vals:
                A1 = frozenset(v for v in S if x[v] > r)
                S1 = frozenset(v for v in S if x[v] <= r + h)
                A2 = frozenset(v for v in S1 if y[v] > r)
                S2 = frozenset(v for v in S1 if y[v] <= r + h)
                K2 = frozenset(v for v in S if x[v] + y[v] <= r + h)
                assert K <= K2 <= S2 and S2 - K2 <= interval
                assert 2 * volume(S2 - K2) <= volume(pending)
                Q = eta2 * cost(S2 - K2) + 2 * B * (4 * cost(A1 & S1) + cost(A2 & S2))
                choices.append((Q, r, A1, S1, A2, S2, K2))
        Q, r, A1, S1, A2, S2, K2 = min(choices, key=lambda item: item[:2])
        assert Q <= eta * cost(pending)
        stats["central_growth"] += bool(K2 - K)
        stats["still_pending"] += bool(S2 - K2)
        stats["central_overlap"] += len(A1 & S1) + len(A2 & S2)
        left = extract(A1, A1 & S1, 4 * B)
        right = extract(A2, A2 & S2, B)
        mid = central(S2, K2, i + 1, diameter + 2 * (r + h))
        return left + mid + right

    for _ in range(L):
        p = cost(V)
        if central_entry:
            d = dist(V)
            assert all(4 * volume(frozenset(v for v in V if t[v] <= R)) > 3 * volume(V)
                       for t in (d[0], {v: d[v][0] for v in V}))
            K = frozenset(v for v in V if d[0][v] + d[v][0] <= 2 * R)
            leaves += central(V, K, 1, 4 * R)
            s = volume(V)
            assert (cost(V) - 2 * p) * 64 * L <= log_floor(s ** 64) * p
        else:
            leaves += call(V)
        assert cost(V) <= 3 * p
    counts = Counter(v for S in leaves for v in S)
    assert all(counts[v] and price[v] == (initial[v] << counts[v]) for v in V)
    assert cost(V) <= sum(initial) * 3 ** L
    if not high_price:
        assert max(counts.values()) < 3 * L
    stats["graphs"] += 1
    stats["leaf_occurrences"] += sum(counts.values())
    test_walks(V, leaves * 3, edges, 3 * L * h)


def test_walks(V, leaves, edges, horizon):
    """Shortest possible failure under greedy lifting, including zero cycles."""
    occ = {v: [i for i, S in enumerate(leaves) if v in S] for v in V}
    outgoing = {v: [] for v in V}
    for u, v, w in edges:
        outgoing[u].append((v, w))
    dist = {(occ[v][0], v): 0 for v in V}
    heap = [(0, occ[v][0], v) for v in V]
    from heapq import heapify
    heapify(heap)
    while heap:
        d, i, u = heappop(heap)
        if dist[i, u] != d:
            continue
        for v, w in outgoing[u]:
            j = next((t for t in occ[v] if t >= i), None)
            stats["transitions"] += 1
            if v in leaves[i]:
                assert i == j
            if j is None:
                assert d + w >= horizon
                stats["missing_transitions"] += 1
                continue
            if d + w < dist.get((j, v), INF):
                dist[j, v] = d + w
                heappush(heap, (d + w, j, v))


def arithmetic():
    """Two nested splits with arbitrary overlap, including double overlap."""
    for F in (Fraction(1), Fraction(11, 8), Fraction(2)):
        for eta in (Fraction(1, 50), Fraction(5, 8), Fraction(11, 3), Fraction(23)):
            B = ceil_fraction(3 + eta)
            for h in (1, 3, 8):
                r = 2 * h
                test = (0, r, r + 1, r + h, r + h + 1, INF)
                for x, y in product(test, repeat=2):
                    s1 = x <= r + h
                    s2 = s1 and y <= r + h
                    a1 = x > r
                    a2 = s1 and y > r
                    z1 = s1 and a1
                    z2 = s2 and a2
                    pen = s2 and x + y > r + h
                    # Coefficients from the two split estimates.
                    g = (F + eta * pen) if s2 else 0
                    assert not z2 or 1 + g <= B
                    g += F * a2 * (B if z2 else 1)
                    assert not z1 or 1 + g <= 4 * B
                    g += F * a1 * (4 * B if z1 else 1)
                    assert g == F + F * B * (4 * z1 + z2) + eta * pen
                    stats["coefficient_tests"] += 1
                    stats["double_overlap_cases"] += z1 and z2
    for L in range(1, 257):
        J = L.bit_length()
        total = 4 * 288 * L * J
        for i in range(1, L + 1):
            eta = Fraction((i + 3) ** 2, 16 * L)
            eta2 = Fraction((i + 4) ** 2, 16 * L)
            B = ceil_fraction(3 + eta2)
            a = 256 * (1 + ceil_fraction(1 / eta))
            assert eta2 / 3 + Fraction(10 * B, a) <= eta
            total += 1028 * a
            stats["step_budgets"] += 1
        assert total <= (1 << 22) * L * J - 1


def boundary():
    # A large central clique and outer vertices at all four radial scales.
    n = 20
    clique = list(product(range(12), repeat=2))
    pairs = [(u, v) for u, v in clique if u != v]
    for v in range(12, n):
        pairs.extend([(1, v), (v, 1)])
    _, L, J, H = settings(n, pairs)
    R = H * n
    U = (1 << 22) * L * J * n
    a = 256 * (1 + L) * n
    for shift in (-n, -1, 0, 1, n):
        edges = [(u, v, R if u == 0 or v == 0 else 0) for u, v in pairs if u < 12 and v < 12]
        for v, k in enumerate((1, 1, 1, 1, 1, 8, 64, 512), 12):
            t = k * a + shift
            edges += [(1, v, t), (v, 1, t)]
        run(n, edges, U, central_entry=True)
    # One direction has a cheap shared band when its center is expensive.
    V = 5
    _, L, J, H = settings(V, [(0, 1), (1, 2), (2, 0)])
    U = (1 << 22) * L * J * V
    run(V, [(0, 1, 1), (1, 2, U), (2, 0, 1)], U, high_price=(0,))

    # At the chosen radius the cheap vertex is in both overlaps. Heavy
    # vertices penalize all smaller and all larger allowed radii.
    n = 33
    base = [(u, v) for u, v in product(range(20), repeat=2) if u != v]
    pairs = base + [(u, v) for w in range(20, n) for u, v in ((1, w), (w, 1))]
    _, L, J, H = settings(n, pairs)
    R, U = H * n, (1 << 22) * L * J * n
    a = 256 * (1 + L) * n
    target = 8 * a + a // 2
    edges = [(u, v, R if u == 0 or v == 0 else 0) for u, v in base]
    front = (target + n) // 2
    marks = [(a, a)] * 8 + [(front, target + n - front),
            (target + n + 1, target + n + 1), (target + n, target + n),
            (64 * a, 64 * a), (512 * a, 512 * a)]
    for v, (x, y) in enumerate(marks, 20):
        edges += [(1, v, x), (v, 1, y)]
    before = stats['central_overlap']
    run(n, edges, U, central_entry=True, high_price=(28, 29, 31, 32))
    assert stats['central_overlap'] >= before + 2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int)
    ap.add_argument("--number", type=int, default=211)
    args = ap.parse_args()
    if args.seed is None:
        arithmetic()
        run(1, [(0, 0, 0), (0, 0, 25)], 7)
        pairs = [(u, v) for u, v in product(range(3), repeat=2) if u != v]
        for c in product((-1, 0, 1), repeat=len(pairs)):
            run(3, [(u, v, w) for (u, v), w in zip(pairs, c) if w >= 0], 1)
        boundary()
    else:
        rng = Random(args.seed)
        for _ in range(args.number):
            n = rng.randint(2, 10)
            D = rng.choice((97, 10**7, 10**12))
            raw = []
            for u, v in product(range(n), repeat=2):
                if rng.random() < .34:
                    for _ in range(1 + (rng.random() < .22)):
                        w = rng.choice((0, 1, D // 10**9, D // 50000, D // 2, D, 2 * D))
                        raw.append((u, v, w))
            run(n, raw, D)
    assert stats["missing_transitions"] > 0 and stats["ordinary_splits"] > 0
    print("PASS", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
