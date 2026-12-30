"""Exact finite checks for strong directed low-diameter sampling. Python 3.10+.

This exercises specified executions on quotients. It does not estimate the
sampling law, prove the theorem, or implement its near-linear running time.
"""
import argparse
import collections
import heapq
from itertools import product
from fractions import Fraction
import random

INF = float("inf")
U = 1 << 23
COUNT = collections.Counter()


def windows():
    # In a light draw the common denominator is (2**h - 1)*width.
    # At threshold t, the discarded tail adds width units in this denominator.
    for p in (1, 2, 4, 8):
        h = 8*p
        for width in (1, 2, 5, 11):
            weights = [1 << (h-1-j) for j in range(h) for _ in range(width)]
            cdf = [0]
            for w in weights:
                cdf.append(cdf[-1] + w)
            assert cdf[-1] == ((1 << h) - 1) * width

            def before(t):
                return cdf[max(0, min(t, len(weights)))]

            for b in range(width+1):
                for t in range(-width-1, len(weights)+width+2):
                    mass = before(t+b) - before(t-b)
                    tail = cdf[-1] - before(t)
                    assert width*mass <= 4*b*(tail+width)
                    COUNT["light_windows"] += 1

    for a in range(1, 65):
        radii = list(range(a, 2*a)) + list(range(8*a, 9*a))
        for t in range(10*a+1):
            assert 2*sum(t <= r < 2*t for r in radii) <= len(radii)
            for b in (0, 1, a//2, a):
                assert sum(t-b <= r < t+b for r in radii) <= 2*b
                COUNT["central_windows"] += 1

    assert Fraction(5, 64)-Fraction(25, 8192) > Fraction(9, 128)+Fraction(1, 256)
    assert Fraction(1, 4*2**18)*256**2 == Fraction(1, 16)
    for L in range(1, 257):
        for u in (4096*L*L.bit_length(), (1 << 22)*L, (1 << 31)+L):
            scales = [u//(256*i*i) + u//(1024*L) for i in range(1, 8*L+1)]
            assert 18*sum(scales)*4 < 3*u
            assert min(scales)*2048*L >= u
            assert all(512*i*i*a >= u for i, a in enumerate(scales, 1))
            COUNT["budgets"] += 1


def distances(S, edges):
    # Recompute all original or surviving distances without using the search code.
    d = {i: {j: (0 if i == j else INF) for j in S} for i in S}
    for i, j, w in edges:
        if i in S and j in S:
            d[i][j] = min(d[i][j], w)
    for k in S:
        for i in S:
            for j in S:
                d[i][j] = min(d[i][j], d[i][k]+d[k][j])
    return d


def labels_by_search(S, K, arcs, reverse=False):
    graph = {i: [] for i in S}
    for a, b, w in arcs:
        if a in S and b in S:
            if reverse:
                a, b = b, a
            graph[a].append((b, w))
    q = [(0, v) for v in K]
    heapq.heapify(q)
    d = dict.fromkeys(S, INF)
    for v in K:
        d[v] = 0
    while q:
        cost, v = heapq.heappop(q)
        if cost != d[v]:
            continue
        for z, w in graph[v]:
            if d[z] > cost+w:
                d[z] = cost+w
                heapq.heappush(q, (cost+w, z))
    return d


def volumes(counts, edges):
    # Replace class v by counts[v] vertices on a zero-length bidirected path.
    # Only its first vertex carries external arcs. Parallel arcs contribute once.
    w = [5*a-4 for a in counts]
    for a, b in {(a, b) for a, b, _ in edges if a != b}:
        w[a] += 1
        w[b] += 1
    return w


def check_instance(counts, original, rng, high=False):
    # The unit loop ensures D=U < n with minimum positive length one.
    arcs = original + [(0, 0, 1)]
    assert sum(counts) > U
    assert all(x >= 0 and isinstance(x, int) for _, _, x in arcs)
    rounded = [(i, j, min(x, U+1)) for i, j, x in arcs]
    V = set(range(len(counts)))
    d = volumes(counts, arcs)
    volume = lambda A: sum(d[v] for v in A)
    L = (2*sum(d)-1).bit_length()
    J = L.bit_length()
    assert U >= 4096*L*J
    delta = U//(16*J)
    R = J*delta
    cuts = set()

    def separate(A, B):
        assert A.isdisjoint(B)
        for e, (u, v, _) in enumerate(arcs):
            if u in A and v in B:
                assert e not in cuts
                cuts.add(e)

    def diameter(A):
        tab = distances(A, rounded)
        return max(tab[i][j] for i in A for j in A)

    def solve(T, depth):
        COUNT["calls"] += 1
        assert T and depth <= 5*L
        s = volume(T)

        def recurse(A):
            if not A:
                return []
            assert 6*volume(A) <= 5*s
            return solve(A, depth+1)

        # Exact flags at alpha are among the admissible marking outcomes.
        start = distances(T, rounded)
        heavy = [z for z in sorted(T)
                 if min(volume({x for x in T if start[x][z] <= R}),
                        volume({x for x in T if start[z][x] <= R}))*3 > 2*s]
        S = T.copy()
        left, right = [], []
        if heavy:
            z = heavy[0]
            K = {v for v in T if start[z][v]+start[v][z] <= 2*R}
            assert 3*volume(K) > s
            limit = 4*R
            assert diameter(K) <= limit
            COUNT["heavy"] += 1
            if K == T:
                COUNT["unsplit"] += 1
            for i in range(1, 8*L+1):
                if K == S:
                    break
                a = U//(256*i*i) + U//(1024*L)
                x = labels_by_search(S, K, rounded)
                y = labels_by_search(S, K, rounded, True)
                tab = distances(S, rounded)
                assert all(x[v] == min(tab[u][v] for u in K) for v in S)
                assert all(y[v] == min(tab[v][u] for u in K) for v in S)
                base = 8*a if (high or rng.randrange(2)) else a
                r = rng.randrange(base, base+a)
                A = {v for v in S if x[v] > r}
                B = {v for v in S-A if y[v] > r}
                keep = S-A-B
                grow = {v for v in S if x[v]+y[v] <= r}
                assert K <= grow <= keep
                separate(S-A, A)
                separate(B, keep)
                limit += 2*r
                assert diameter(grow) <= limit <= U
                left.append(A)
                right.append(B)
                COUNT["outer_A"] += bool(A)
                COUNT["outer_B"] += bool(B)
                COUNT["growth"] += grow != K
                COUNT["pending"] += grow != keep
                K, S = grow, keep
            assert S == K
            mid = [K]
        else:
            COUNT["light"] += 1
            for index in range(J):
                if not S:
                    break
                p = 1 << index
                alpha = Fraction(2, 3) if p == 1 else Fraction(1, 2**p)
                outer = (J-index)*delta
                inner = outer-delta
                tab = distances(S, rounded)
                flags = []
                for rev in (False, True):
                    row = {}
                    for z in S:
                        B = {v for v in S if (tab[v][z] if rev else tab[z][v]) <= outer}
                        row[z] = volume(B) <= s*alpha
                    flags.append(row)
                for rev in (False, True):
                    # A possible trace visits all classes in the first draws.
                    # Once tested, a skipped center cannot become eligible again
                    # within the direction. Subsequent failed trials are omitted.
                    order = sorted(S)
                    if (1 << (2*p)) < s:
                        assert 512*J*L*2**(2*p) >= len(order)
                        rng.shuffle(order)
                    for z in order:
                        if z not in S or not flags[rev][z]:
                            continue
                        x = labels_by_search(S, {z}, rounded, rev)
                        if volume({v for v in S if x[v] <= inner})*(1 << (2*p)) < s:
                            COUNT["lower_skip"] += 1
                            continue
                        width = delta//(8*p)
                        j = rng.randrange(8*p)
                        r = inner+j*width+rng.randrange(width)
                        A = {v for v in S if x[v] <= r}
                        assert A and 4*volume(A) <= 5*s*alpha
                        assert s**4 >= (1 << p)*volume(A)**4
                        S -= A
                        if rev:
                            separate(S, A)
                            left.append(A)
                        else:
                            separate(A, S)
                            right.append(A)
                        COUNT["in_peel" if rev else "out_peel"] += 1
                        COUNT["later_phase"] += p > 1
            assert not S
            mid = []
        before = [C for part in left for C in recurse(part)]
        after = [C for part in reversed(right) for C in recurse(part)]
        return before+mid+after

    ordered = solve(V, 0)
    rank = {v: i for i, C in enumerate(ordered) for v in C}
    assert set(rank) == V and sum(map(len, ordered)) == len(V)
    assert cuts == {e for e, (a, b, _) in enumerate(arcs) if rank[a] > rank[b]}
    assert all(arcs[e][2] > 0 for e in cuts)
    remaining = [x for i, x in enumerate(arcs) if i not in cuts]
    after = distances(V, remaining)
    for i in V:
        for j in V:
            if after[i][j] < INF and after[j][i] < INF:
                assert after[i][j] <= U
                assert rank[i] == rank[j]
    COUNT["instances"] += 1
    COUNT["terminal_sets"] += len(ordered)
    COUNT["removed_arcs"] += len(cuts)


def base_cases():
    rng = random.Random(46091)
    R = 5*(U//80)
    edges = [(i, j) for i in range(3) for j in range(3) if i != j]
    for choices in product((None, 0, U//4), repeat=len(edges)):
        arcs = [(i, j, x) for (i, j), x in zip(edges, choices) if x is not None]
        check_instance([U]*3, arcs, rng)
    # A central ball at its round trip limit, followed by peripheral vertices.
    a = U//256+U//(1024*30)
    for distance in (1, a, 4*a, 7*a):
        arcs = [(0, 1, R), (1, 0, R), (1, 2, distance), (2, 1, distance),
                (2, 3, a), (3, 2, a), (0, 4, 0), (4, 0, 3*U),
                (5, 0, 0), (0, 5, 2*U)]
        check_instance([U*4, U*2, 90, 5, 99, 33], arcs, rng, True)
    # Many small, widely separated classes trigger later phases.
    check_instance([U]*16, [(i, (i+1) % 16, U) for i in range(16)], rng)


def random_cases(seed, number):
    rng = random.Random(seed)
    for _ in range(number):
        k = rng.randint(3, 14)
        counts = [rng.choice((1, 2, 2079, U//8, U, 2*U)) for _ in range(k)]
        counts[rng.randrange(k)] += U+1
        arcs = []
        for i in range(k):
            for j in range(k):
                if rng.random() < 0.26:
                    for _ in range(1+(rng.random() < 0.12)):
                        w = rng.choice((0, 1, 10**4, U//100, U//2, 3*U,
                                        rng.randrange(1, U//8)))
                        arcs.append((i, j, w))
        check_instance(counts, arcs, rng)


def boundary_cases(seed):
    # The anchor is at the exact limit of the initial closed round trip.
    # Each trial uses a new asymmetric pair of paths to that anchor.
    rng = random.Random(seed)
    R = 5*(U//80)
    for j in range(96):
        forward = rng.randrange(1, 2*R)
        counts = [U*7, U] + [rng.randrange(1, 1001) for _ in range(6)]
        arcs = [(0, 1, forward), (1, 0, 2*R-forward)]
        for v in range(2, 8):
            u = rng.randrange(1, v)
            d = rng.choice((128, U//256, U//37))
            arcs += [(u, v, d), (v, u, d+rng.randrange(1, 2048))]
        check_instance(counts, arcs, rng, j % 2 == 0)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not disable assertions.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int)
    parser.add_argument("--number", type=int, default=257)
    parser.add_argument("--boundary", type=int)
    options = parser.parse_args()
    if options.boundary is not None:
        boundary_cases(options.boundary)
    elif options.seed is None:
        windows()
        base_cases()
    else:
        random_cases(options.seed, options.number)
    for key in sorted(COUNT):
        print(key, COUNT[key])
    print("PASS")
