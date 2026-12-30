"""Small exact tests of the directed decomposition argument, Python 3.10+.

Each entry of counts is a class joined by a bidirected path of zero lengths.
Only the first vertex of a class has external arcs. No split can separate it
from its other vertices. This is an exact quotient, including the additional
incidences in the paper's volume. No large graph is allocated.

This is a verifier, not the running-time implementation. It scans both
directions, uses a fixed tie rule, and makes small copies for clarity.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import argparse
import random

INF = float("inf")
STATS = Counter()


def ceiling(x):
    return -(-x.numerator // x.denominator)


def metric_lengths(n, edges, D):
    pos = [w for u, v, w in edges if w > 0]
    U = min(n, ceiling(Fraction(D, min(pos)))) if pos else 1
    result = []
    for u, v, w in edges:
        x = Fraction(U * w, D)
        z = ceiling(x) if U < n else int(2 * x)
        z = min(z, U + 1)
        assert z * D <= 2 * U * w
        result.append((u, v, z))
    return U, result


def degrees(counts, edges):
    # A class of size a has volume a + 4(a-1) before external arcs.
    vol = [5 * a - 4 for a in counts]
    for u, v in {(u, v) for u, v, w in edges if u != v}:
        vol[u] += 1
        vol[v] += 1
    return vol


def dist(S, edges):
    d = {i: {j: 0 if i == j else INF for j in S} for i in S}
    for i, j, w in edges:
        if i in S and j in S:
            d[i][j] = min(d[i][j], w)
    for k in S:
        for i in S:
            for j in S:
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d


def check_components(S, edges, deleted, original, D):
    # A separate transitive closure tests the surviving strong components.
    reach = {v: {v} for v in S}
    for j, (u, v, _) in enumerate(edges):
        if j not in deleted:
            reach[u].add(v)
    for k in S:
        for v in S:
            if k in reach[v]:
                reach[v] |= reach[k]
    for u in S:
        for v in reach[u]:
            if u in reach[v]:
                assert original[u][v] <= D


@dataclass
class Node:
    S: frozenset
    direction: int = -1     # 0 out, 1 in, -1 terminal
    r: int = 0
    d: dict = None
    left: object = None
    right: object = None
    label: int = -1

    def direct(self, v, t, h):
        """Evaluate (4) independently of the interval propagation."""
        assert v in self.S
        if self.direction < 0:
            return self.label
        if self.direction == 0:
            right = self.d[v] <= self.r + t
        else:
            right = self.d[v] > self.r + h - t
        child = self.right if right else self.left
        return child.direct(v, t, h)

    def records(self, Iv, out, h, rank=0):
        """Generate the leaf intervals, including empty-domain occurrences."""
        if self.direction < 0:
            self.label = rank
            for v, (a, b) in Iv.items():
                if a < b:
                    out[v].append((a, b, rank))
            return rank + 1
        il, ir = {}, {}
        for v, (a, b) in Iv.items():
            split = (self.d[v] - self.r if self.direction == 0
                     else self.r + h - self.d[v] + 1)
            c = max(a, min(b, split))
            if v in self.left.S:
                il[v] = (a, c)
            else:
                assert a == c
            if v in self.right.S:
                ir[v] = (c, b)
            else:
                assert c == b
        k = self.left.records(il, out, h, rank)
        return self.right.records(ir, out, h, k)


class Block:
    def __init__(self, vol, edges, prices, U, L, H, h):
        self.vol, self.edges, self.c = vol, edges, prices
        self.U, self.L, self.H, self.h = U, L, H, h
        self.m = [0] * len(vol)
        self.full = dist(range(len(vol)), edges)

    def size(self, S):
        return sum(self.vol[v] for v in S)

    def price(self, S):
        return sum(self.c[v] for v in S)

    def band(self, S, d, outside):
        s, W = self.size(S), self.price(S)
        H, h = self.H, self.h

        def term(i):
            if outside:
                return frozenset(v for v in S if d[v] > (2 * H - i) * h)
            return frozenset(v for v in S if d[v] <= i * h)

        X = term(0)
        if not X:
            assert outside
            return None
        for i in range(H):
            Y = term(i + 1)
            x, a = self.size(X), self.size(Y)
            if 4 * a > 3 * s:
                assert not outside
                return None
            j = (s // a).bit_length()
            z = self.price(Y - X)
            if 48 * self.L * z * s <= j * self.price(Y) * s + x * W:
                assert 18 * self.L * z * s <= j * self.price(Y) * s + 3 * x * self.price(S - X)
                r = (2 * H - i - 1 if outside else i) * h
                return i, r, X, Y
            STATS["rejected_bands"] += 1
            assert X < Y
            X = Y
        raise AssertionError("band lemma failed")

    def terminal(self, S):
        STATS["terminal_nodes"] += 1
        assert S and all(self.full[u][v] <= self.U for u in S for v in S)
        for v in S:
            self.c[v] *= 2
            self.m[v] += 1
        return Node(S)

    def split(self, S, f, d, band, outside, after):
        _, r, X, A = band
        B, Z = S - X, A - X
        assert X and A < S and B < S and B and A | B == S
        STATS["outside" if outside else "ordinary"] += 1
        STATS["in" if f else "out"] += 1
        if Z:
            STATS["overlaps"] += 1
            STATS["outer_overlap" if outside else "ordinary_overlap"] += 1
        for v in Z:
            self.c[v] *= 3
        first = self.grow(A)
        for v in Z:
            assert self.c[v] % 3 == 0
            self.c[v] //= 3
        second = after(B)
        ball, other = (second, first) if outside else (first, second)
        assert ball.S == frozenset(v for v in S if d[v] <= r + self.h)
        assert other.S == frozenset(v for v in S if d[v] > r)
        left, right = (ball, other) if f else (other, ball)
        return Node(S, f, r, d, left, right)

    def grow(self, T):
        q = min(T)
        matrix = dist(T, self.edges)
        ds = [matrix[q], {v: matrix[v][q] for v in T}]
        answers = [(b[0], f, b) for f in range(2)
                   if (b := self.band(T, ds[f], False)) is not None]
        if answers:
            _, f, b = min(answers)
            return self.split(T, f, ds[f], b, False, self.grow)
        STATS["both_overflow"] += 1

        def cleanup(S, f=0):
            if f == 2:
                assert 2 * self.size(S) > self.size(T)
                return self.terminal(S)
            b = self.band(S, ds[f], True)
            if b is None:
                return cleanup(S, f + 1)
            if f and S != T:
                STATS["two_outer_cuts"] += 1
            return self.split(S, f, ds[f], b, True, lambda B: cleanup(B, f + 1))

        return cleanup(T)


def intervals(left, right, base, target):
    i = j = 0
    while i < len(left) and j < len(right):
        a, b, u = left[i]
        c, d, v = right[j]
        lo, hi = base + max(a, c), base + min(b, d)
        if u > v and lo < hi:
            if target and target[-1][1] == lo:
                target[-1] = (target[-1][0], hi)
            else:
                target.append((lo, hi))
        i += b <= d
        j += d <= b
    assert i == len(left) and j == len(right)


class SparseIndex:
    """Store just nonempty canonical ranges. Queries here descend from root."""
    def __init__(self, q, runs):
        self.q = q
        self.data = {}

        def insert(lo, hi, a, b, edge):
            if a <= lo and hi <= b:
                self.data.setdefault((lo, hi), []).append(edge)
                return
            mid = (lo + hi) // 2
            if a < mid:
                insert(lo, mid, a, b, edge)
            if b > mid:
                insert(mid, hi, a, b, edge)

        for e, cuts in enumerate(runs):
            for a, b in cuts:
                insert(0, q, a, b, e)

    def query(self, t):
        lo, hi, result = 0, self.q, []
        while True:
            result.extend(self.data.get((lo, hi), ()))
            if hi == lo + 1:
                assert len(set(result)) == len(result)
                return set(result)
            mid = (lo + hi) // 2
            if t < mid:
                hi = mid
            else:
                lo = mid

def verify(counts, edges, D):
    assert D > 0 and counts and min(counts) >= 1 and all(e[2] >= 0 for e in edges)
    S = frozenset(range(len(counts)))
    n = sum(counts)
    vol = degrees(counts, edges)
    L = (2 * sum(vol) - 1).bit_length()
    J = L.bit_length()
    H = 288 * L * J
    U, ints = metric_lengths(n, edges, D)
    original = dist(S, edges)
    integer = dist(S, ints)
    for v in S:
        for u in S:
            if integer[u][v] <= U:
                assert original[u][v] <= D
    STATS["instances"] += 1
    if U < 4 * H:
        removed = {i for i, (a, b, z) in enumerate(ints) if z}
        assert all(D <= 48 * H * edges[i][2] for i in removed)
        check_components(S, edges, removed, original, D)
        STATS["one_cut_branch"] += 1
        return
    h = U // (4 * H)
    q = L * h
    assert q * 1152 * J <= U
    prices = list(counts)
    M = [0] * len(counts)
    runs = [[] for _ in edges]
    desired = {}
    for k in range(L):
        old = prices.copy()
        worker = Block(vol, ints, prices, U, L, H, h)
        tree = worker.grow(S)
        rec = [[] for _ in counts]
        tree.records({v: (0, h) for v in S}, rec, h)
        for v in S:
            assert rec[v][0][0] == 0 and rec[v][-1][1] == h
            assert all(b == c and i < j for (_, b, i), (c, _, j) in zip(rec[v], rec[v][1:]))
            assert len(rec[v]) <= worker.m[v]
            M[v] += worker.m[v]
            assert prices[v] == old[v] * (1 << worker.m[v])
        assert sum(prices) <= 3 * sum(old)
        direct_labels = [[tree.direct(v, t, h) for v in range(len(counts))]
                         for t in range(h)]
        for j, (u, v, z) in enumerate(ints):
            intervals(rec[u], rec[v], k * h, runs[j])
            for t in range(h - z):
                assert direct_labels[t][u] <= direct_labels[t + z][v]
                STATS["time_inequalities"] += 1
        for t, labels in enumerate(direct_labels):
            for v in S:
                assert [b for x, y, b in rec[v] if x <= t < y] == [labels[v]]
            deleted = {i for i, (u, v, _) in enumerate(edges) if labels[u] > labels[v]}
            check_components(S, edges, deleted, original, D)
            desired[k * h + t] = deleted
            STATS["scc_checks"] += 1
    assert max(M) < 3 * L
    assert sum(prices) == sum(a * (1 << b) for a, b in zip(counts, M)) <= n * 3 ** L
    for i, (u, v, z) in enumerate(ints):
        mass = sum(b - a for a, b in runs[i])
        assert mass <= z * M[v]
        assert mass * D <= q * 48 * H * edges[i][2]
        assert len(runs[i]) <= M[u] + M[v]
        assert all(a < b for a, b in runs[i])
        assert all(b < c for (_, b), (c, _) in zip(runs[i], runs[i][1:]))
    index = SparseIndex(q, runs)
    for j, req in desired.items():
        assert index.query(j) == req
        STATS["index_queries"] += 1
    STATS["blocks"] += L
    STATS["full_constructions"] += 1


def fixtures():
    verify([1], [], 1)
    verify([1, 2, 3], [(0, 1, 0), (1, 0, 0), (1, 2, 0)], 5)
    verify([1, 2], [(0, 1, Fraction(1, 9)), (1, 0, 7), (0, 0, 1)], Fraction(3, 5))
    verify([4, 3, 2], [(0, 1, 5), (1, 2, 5), (2, 0, 5)], 11)
    B = 1 << 23
    counts = [B, 1, B]
    h, R = scales(counts)
    # The middle vertex is overlapped until its price becomes too high.
    verify(counts, [(0, 1, h - 1), (1, 2, h - 1), (2, 0, 5 * R), (0, 1, h + 2)], 2 * sum(counts))
    counts = [B, B // 20, 1, B // 20, 1]
    h, R = scales(counts)
    around = [(0, 1, 2 * R + 1), (0, 2, 2 * R - h // 2), (1, 0, 0),
              (2, 0, 1), (0, 3, 0), (0, 4, 1), (3, 0, 2 * R + 1),
              (4, 0, 2 * R - h // 2), (2, 1, h), (3, 4, h), (4, 4, 0)]
    verify(counts, around, 2 * sum(counts))
    # Ceiling branch with U smaller than n.
    verify([B, B, B], [(0, 1, 3), (1, 2, 3), (2, 0, 9 * B)], 3 * B)
    assert STATS["ordinary_overlap"] and STATS["outer_overlap"] and STATS["two_outer_cuts"]


def scales(counts):
    # Used only to choose stresses. Test cases stay clear of a binary boundary.
    L = (2 * (5 * sum(counts) - 4 * len(counts)) - 1).bit_length()
    H = 288 * L * L.bit_length()
    h = sum(counts) // (4 * H)
    return h, h * H


def exhaustive():
    # All 729 assignments on six ordered pairs, independently absent, zero or long.
    counts = [1 << 18] * 3
    arcs = [(u, v) for u in range(3) for v in range(3) if u != v]
    for lengths in product([None, 0, sum(counts) + 1], repeat=len(arcs)):
        edges = [(u, v, w) for (u, v), w in zip(arcs, lengths) if w is not None]
        # A positive loop keeps the ceiling in U inactive, even for zero arcs.
        verify(counts, edges + [(0, 0, 1)], 2 * sum(counts))


def sampled(seed, total):
    rng = random.Random(seed)
    for _ in range(total):
        k = rng.randrange(3, 9)
        counts = [rng.choice([1, 2, (1 << 16) + 7, (1 << 18) + 3]) for _ in range(k)]
        counts[rng.randrange(k)] = 1 << 21
        h, R = scales(counts)
        n = sum(counts)
        D = Fraction(2 * n * 7, 11)
        options = [0, 1, h // 2, h - 1, h, h + 1, R - 1, R + 1, 2 * R,
                   2 * R + 1, n, 4 * n]
        edges = [(0, 0, Fraction(7, 11))]
        for _ in range(rng.randint(k, k * k)):
            u, v = rng.randrange(k), rng.randrange(k)
            w = 7 * rng.choice(options) + rng.randrange(7)
            edges.append((u, v, Fraction(w, 11)))
        verify(counts, edges, D)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O. The checks use Python assertions.")
    p = argparse.ArgumentParser()
    p.add_argument("--suite", choices=["fixed", "exhaustive", "sampled", "all"], default="all")
    p.add_argument("--seed", type=int, default=26771)
    p.add_argument("--cases", type=int, default=80)
    a = p.parse_args()
    if a.suite in ("fixed", "all"):
        fixtures()
    if a.suite in ("exhaustive", "all"):
        exhaustive()
    if a.suite in ("sampled", "all"):
        sampled(a.seed, a.cases)
    print("PASS", a.suite, "seed", a.seed, "cases", a.cases)
    for k in sorted(STATS):
        print(k, STATS[k])


if __name__ == "__main__":
    main()

