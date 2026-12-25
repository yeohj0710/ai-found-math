"""Exhaustive finite reference for the composition in the companion paper.

Small degree thresholds expose branches that the asymptotic cutoffs skip.
The sparse oracle splits by exhaustive cuts, evaluating stars by their exact
minority costs. Trimming uses an exact maximum over all subsets. Neither
oracle has near-linear running time. All checks use rational arithmetic.
Run with Python 3.10+ and assertions enabled, alongside verify_density.py.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
import json
import random

from verify_density import color, cube_pairs

stats = Counter()
rng = random.Random(730151)
D = 4
Q = 2


def sets(X):
    a = sorted(X)
    for r in range(len(a)+1):
        for S in combinations(a, r):
            yield frozenset(S)


def mass(w, S):
    return sum(w.get(v, 0) for v in S)


def degrees(E):
    d = Counter()
    for (x, y), a in E.items():
        d[x] += a
        d[y] += a
    return d


def sub(E, X):
    return Counter({(x, y): a for (x, y), a in E.items() if x in X and y in X})


def cut(E, S):
    return sum(a for (x, y), a in E.items() if (x in S) != (y in S))


def loss(w, parts, S):
    return sum(min(mass(w, C & S), mass(w, C - S)) for C in parts)


def crossing(E, parts):
    return sum(cut(E, C) for C in parts)//2


def validate(X, E, w, parts, eta, name):
    assert all(parts) and set().union(*parts) == X and sum(map(len, parts)) == len(X)
    assert crossing(E, parts) <= eta*mass(w, X)
    K = F(1)
    for S in sets(X):
        if min(X) in S:
            continue
        boundary = cut(E, S)
        L = loss(w, parts, S)
        if boundary == 0:
            assert L == 0
        else:
            K = max(K, F(L, boundary))
        stats[name+"_cuts"] += 1
    return K


def oracle(X, w, eta, stars):
    # For fixed original sides the best placement of one hub costs its minority.
    # Solve the projected star problem recursively by complete enumeration.
    depth = max(1, mass(w, X).bit_length())
    phi = eta/depth

    def local(A, B):
        return sum(min(mass(z, A), mass(z, B)) for z in stars)

    def recurse(Y):
        for A in sets(Y):
            if not A or min(Y) in A:
                continue
            B = Y-A
            if local(A, B) <= phi*min(mass(w, A), mass(w, B)):
                return recurse(A)+recurse(B)
        return [Y]

    parts = recurse(X)
    # Place each hub at the part of greatest incident mass.
    cost = sum(mass(z, X)-max(mass(z, C) for C in parts) for z in stars)
    assert cost <= eta*mass(w, X)
    stats["nonzero_oracle_boundaries"] += int(cost > 0)
    for A in sets(X):
        if min(X) not in A:
            assert phi*loss(w, parts, A) <= local(A, X-A)
            stats["oracle_cuts"] += 1
    return parts


def base(X, E, eta):
    w = degrees(E)
    parts = oracle(X, w, eta, [{x: a, y: a} for (x, y), a in E.items() if x != y])
    validate(X, E, w, parts, eta, "base")
    return parts


def merge(X, E, w, pieces, eta, child_eta):
    stars = []
    reconstruction = Counter()
    for scale, G, P in pieces:
        d = degrees(G)
        assert crossing(G, P) <= child_eta*sum(d.values())
        for C in P:
            stars.append({v: scale*d[v] for v in C if d[v]})
        for key, val in G.items():
            reconstruction[key] += scale*val
    assert reconstruction == E
    d = degrees(E)
    for v in X:
        assert w.get(v, 0) >= d[v]
        if w.get(v, 0) > d[v]:
            stars.append({v: w[v]-d[v]})
            stats["private_leaves"] += 1
    P = oracle(X, w, eta, stars)
    validate(X, E, w, P, eta+child_eta, "star")
    return P


def layers(X, E, w, eta, groups, parent_size):
    pieces = []
    for block in groups:
        for bit in range(max(block.values(), default=0).bit_length()):
            G = Counter({e: 1 for e, m in block.items() if m >> bit & 1})
            if G:
                Y = frozenset(degrees(G))
                if len(Y) >= parent_size:
                    # A tiny block need not meet the asymptotic size reduction.
                    P = base(Y, G, eta)
                    stats["small_fallbacks"] += 1
                else:
                    P = simple(Y, G, eta)
                    stats["shrinking_layers"] += 1
                pieces.append((1 << bit, G, P))
    return merge(X, E, w, pieces, eta, eta)


def simple(X, E, eta):
    assert all(a == 1 for a in E.values())
    low = Counter()
    F0 = E.copy()
    while F0:
        d = degrees(F0)
        v = min(d, key=lambda x: (d[x], x))
        if d[v] >= D:
            break
        for e in list(F0):
            if v in e:
                low[e] = F0.pop(e)
    assert sum(low.values()) <= len(X)*D
    if not F0:
        return base(X, E, eta)
    stats["nonempty_cores"] += 1
    w = degrees(F0)
    Y = frozenset(w)
    ell = (4*(len(Y)+len(F0))-1).bit_length()
    lam = 8*Q*(ell+1)
    tau = eta/(4096*lam)
    near = {v: set() for v in Y}
    for x, y in F0:
        near[x].add(y)
        near[y].add(x)
    ids = sorted(Y)
    rank = {v: j for j, v in enumerate(ids)}
    grouped = defaultdict(Counter)
    for t in sorted({1 << (w[v].bit_length()-1) for v in Y}):
        centers = [v for v in ids if t <= w[v] < 2*t]
        b = t//Q
        targets = [{rank[x] for x in near[v]} for v in centers]
        bins = color(len(Y), targets+[set(range(len(Y)))], b)
        for v in centers:
            rows = [{ids[z] for z in B} & near[v] for B in bins]
            assert all(Q <= 2*len(B) <= 8*Q for B in rows)
            for i, j in [(i, i) for i in range(b)]+cube_pairs(b):
                pairs = combinations(rows[i], 2) if i == j else product(rows[i], rows[j])
                for x, y in pairs:
                    grouped[t, i, j][min(x, y), max(x, y)] += 1
    H = sum(grouped.values(), Counter())
    dh = degrees(H)
    PH = layers(Y, H, dh, tau, grouped.values(), len(Y))
    KH = validate(Y, H, dh, PH, 3*tau, "neighborhood")
    big = [C for C in PH if len(C)*2 > D]
    omitted = Y - set().union(*big)
    assert mass(w, omitted) <= 64*crossing(H, PH) <= 192*tau*lam*mass(w, Y)
    for A in sets(Y):
        assert loss(w, big, A) <= 2*lam*KH*cut(F0, A)
    block = {v: j for j, C in enumerate(big) for v in C}
    R = Counter()
    for (x, y), a in F0.items():
        if x in block and y in block and block[x] != block[y]:
            R[tuple(sorted((block[x], block[y])))] += a
    W = {i: mass(w, C) for i, C in enumerate(big)}
    Z = frozenset(W)
    PR = layers(Z, R, W, tau, [R], len(Y))
    KR = validate(Z, R, W, PR, 3*tau, "quotient")
    PF = [frozenset().union(*(big[j] for j in C)) for C in PR]+[frozenset([i]) for i in omitted]
    stats["original_quotient_with_edges"] += int(bool(R))
    stats["joined_after_quotient"] += int(len(PR) < len(big))
    KF = validate(Y, F0, w, PF, (192*lam+3)*tau, "lift")
    assert KF <= 2*lam*KH + (1+2*lam*KH)*KR
    pieces = [(1, F0, PF)]
    if low:
        pieces.append((1, low, base(frozenset(degrees(low)), low, tau)))
        stats["low_high_merges"] += 1
    P = merge(X, E, degrees(E), pieces, tau, (192*lam+3)*tau)
    validate(X, E, degrees(E), P, eta, "simple")
    return P


def trim(X, E, w, b, K):
    ell = (2*mass(w, X)-1).bit_length()+1
    Y = X
    for j in range(ell):
        H = sub(E, Y)
        a = Counter(b)
        for (x, y), t in E.items():
            if (x in Y) != (y in Y):
                a[x if x in Y else y] += K*t
        scores = {S: 4*ell*(mass(a, S)-K*cut(H, S))-(ell+j)*mass(w, S)
                  for S in sets(Y)}
        A = max(scores, key=scores.get)
        if scores[A] <= 0:
            for S in sets(Y):
                assert min(mass(w, S), mass(w, Y-S)) <= 4*K*cut(H, S)
                stats["induced_core_cuts"] += 1
            return Y
        Y = Y-A
        U = X-Y
        assert mass(w, U)+8*K*cut(E, U) <= 8*mass(b, U)
        assert mass(w, U)*8 <= mass(w, X)
        stats["trim_removals"] += 1
    raise AssertionError("geometric descent failed")


def pipeline(E, xi, partitioner=None):
    X = frozenset(degrees(E))
    w = degrees(E)
    # Loops are kept in w but do not cross any cut.
    G = Counter({e: a for e, a in E.items() if e[0] != e[1]})
    ell = (4*(len(X)+sum(E.values()))-1).bit_length()
    kappa = F(1, 256)
    eta = kappa*xi/(16*ell)
    claim = {}

    def solve(Y):
        if len(Y) < 2:
            return [Y] if Y else []
        T = mass(w, Y)
        H = sub(G, Y)
        if partitioner is None:
            P = layers(Y, H, w, eta/4, [H], len(Y)+1)
        else:
            P = partitioner(Y, H, w, eta)
        K0 = validate(Y, H, w, P, eta, "ambient")
        B = max(P, key=lambda C: mass(w, C))
        if mass(w, B) <= (1-kappa)*T:
            A = frozenset()
            for C in [B]+[C for C in P if C != B]:
                A |= C
                if mass(w, A) >= kappa*T:
                    break
            assert mass(w, Y-A) >= kappa*T and cut(H, A) <= eta*T
            stats["balanced_splits"] += 1
            return solve(A)+solve(Y-A)
        K = ceil(max(2*K0, 1/eta))
        b = {v: w[v] for v in Y-B}
        for S in sets(Y):
            if 2*mass(w, S) <= T:
                assert mass(w, S) <= K*cut(H, S)+mass(b, S)
                stats["deficit_checks"] += 1
        Z = trim(Y, H, w, b, K)
        claim[Z] = K
        return [Z]+solve(Y-Z)
    ans = solve(X)
    assert sum(map(len, ans)) == len(X) and frozenset().union(*ans) == X
    assert crossing(E, ans) <= xi*sum(E.values())
    for C in ans:
        for A in sets(C):
            if min(C) in A:
                continue
            assert min(mass(w, A), mass(w, C-A)) <= 4*claim.get(C, 1)*cut(sub(E, C), A)
            stats["final_induced_cuts"] += 1
    stats["complete_instances"] += 1
    return ans


def dyadic_down(x):
    k = x.numerator.bit_length()-x.denominator.bit_length()
    y = F(2)**k
    return y if y <= x else y/2


def capacities():
    for i in range(80):
        n = rng.randint(2, 7)
        X = frozenset(range(n))
        E = Counter()
        for _ in range(2*n):
            e = tuple(sorted(rng.choices(range(n), k=2)))
            E[e] += F(2)**rng.randint(-95, 95)/rng.randint(1, 999)
        xi = F(1, 2**(i % 5))
        w = degrees(E)
        if i % 2:
            for v in X:
                w[v] += F(rng.randrange(2**16), rng.randrange(1, 999))
        W = sum(w.values())
        W0 = sum(dyadic_down(a) for a in w.values() if a)
        assert W/2 < W0 <= W
        z = xi*W0/(8*(n+len(E)))
        H = Counter({e: v//z for e, v in E.items() if v >= z})
        d = degrees(H)
        for v in X:
            extra = ceil((w[v]/z-d[v])/2)
            if extra:
                H[v, v] += extra
        dh = degrees(H)
        assert all(w[v] <= z*dh[v] < w[v]+2*z for v in X)
        assert W/2 <= z*sum(H.values()) <= W/2+n*z
        for A in sets(X):
            assert 0 <= cut(E, A)-z*cut(H, A) <= z*len(E)
            stats["capacity_cuts"] += 1
        parts = pipeline(H, xi/4)
        assert crossing(E, parts) <= xi*W/2
        for C in parts:
            for A in sets(C):
                assert cut(sub(E, C), A) >= z*cut(sub(H, C), A)
        stats["rational_weight_cases"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for n in (4, 5, 6):
        bip = Counter({(i, j): 1 for i in range(n) for j in range(n, 2*n)})
        P = pipeline(bip, F(1, 4))
        assert len(P) == 1
        bip[0, 2*n] = 1
        P = pipeline(bip, F(1, 4))
        assert len(P) == 1
    for n in (5, 6, 8, 9, 10):
        E = Counter({e: 1 for e in combinations(range(n), 2)})
        assert len(pipeline(E, F(1, 4))) == 1
    for t in (2**16, 2**32):
        E = Counter({e: t for e in combinations(range(5), 2)})
        E.update({e: t for e in combinations(range(5, 10), 2)})
        E[4, 5] = 1
        P = pipeline(E, F(1, 4))
        if t > 2**16:
            assert len(P) == 2 and crossing(E, P) == 1
    E = Counter({e: 4096 for e in combinations(range(5), 2)})
    E[5, 5] = 1
    assert len(pipeline(E, F(1, 4))) == 2
    capacities()
    for key in ("joined_after_quotient", "nonzero_oracle_boundaries", "low_high_merges",
                "balanced_splits", "trim_removals", "private_leaves"):
        assert stats[key] > 0
    print(json.dumps({"seed": 730151, "checks": stats,
                      "scope": "Exhaustive replacement oracles and toy thresholds only."},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
