"""Exact small checks for Gaussian Storey testing. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import ceil
from pathlib import Path
import csv, sys


def block_integral(M, b, q, lam):
    """Integrate (2) over two independent Uniform(0,1) variables.

    For sorted constant blocks it suffices to inspect end ranks. The grid
    includes all possible end-rank cutoffs and the estimator's boundary.
    """
    def threshold(rank, above):
        return min(lam, q * (1 - lam) * rank / (1 + above))

    cut = sorted({F(0), F(1), lam} | {
        threshold(k, a) for k in (M, b, M+b) for a in (0, M, b, M+b)})
    intervals = [((u+v)/2, v-u) for u, v in zip(cut, cut[1:])]
    probability = F(0)
    for (x, dx), (y, dy) in product(intervals, repeat=2):
        above = M*(x > lam) + b*(y > lam)
        rank = accepted = 0
        for p, count in sorted(((x, M), (y, b))):
            rank += count
            if p <= threshold(rank, above):
                accepted = rank
        if accepted:
            probability += dx*dy
    return probability


def check_examples(out):
    rows = []
    half = F(1, 2)
    for q in (F(1, 20), F(1, 10)):
        for m in (1000, 10000, 100000, 1000000):
            b = (q*m - 1) // (1+q)
            M = m-b
            assert q*M >= 1+b and q*b < 1+M
            exact = block_integral(M, b, q, half)
            assert exact == half + q*b/(4*(1+M))
            rows.append([str(q), m, M, b, str(exact), f"{float(exact):.9f}"])
    if out:
        print("q,m,M,b,exact_global_fdr,rounded_global_fdr")
        for row in rows:
            print(*row, sep=",")
    else:
        file = Path(__file__).with_name("two_groups.csv")
        with file.open(encoding="utf-8", newline="") as fp:
            stored = list(csv.reader(fp))
        assert stored[1:] == [list(map(str, row)) for row in rows]
        print(len(rows), "two-group probabilities verified by exact integration")


def check_levels():
    count = 0
    for lam, q, b in product((F(1, 4), F(1, 2), F(3, 4)),
                              (F(1, 10**k) for k in range(2, 8)),
                              (2, 3, 23, 100, 10**9+7)):
        K = 4/(1-lam)
        M = ceil(K*b/q)
        r = q*q*(1-lam)/(K+2*q)
        lo = q*(1-lam)*b/(1+M+b)
        hi = q*(1-lam)*b/(1+M)
        u = q*q*(1-lam)/K
        assert q*(1-lam)*M/(1+b) >= lam
        assert r <= lo <= hi <= u < lam
        assert (u/r-1)**5 <= r**2
        count += 1
    print(count, "level comparisons in (22) verified")


def cycles(length):
    # Fix the least vertex and the orientation.
    for t in permutations(range(4), length):
        if min(t) == t[0] and t[1] < t[-1]:
            yield frozenset(tuple(sorted(pair)) for pair in zip(t, t[1:]+t[:1]))


def check_cycles():
    # N=4 gives rational weights. Every edge has exponent at most two
    # in a product of two cycles. Independent uniform signs therefore
    # give exactly the same first two moments as independent normal noises.
    edges = list(combinations(range(4), 2))
    sets = [list(cycles(k)) for k in (3, 4)]
    assert list(map(len, sets)) == [4, 3]
    p = 0
    for s, group in product((F(0), F(1, 3), F(1, 2), F(1)),
                            sets + [sets[0]+sets[1]]):
        h = s/2
        mean = sum((h/2)**len(c) for c in group)
        second = F(0)
        for a, b in product(group, repeat=2):
            second += ((1+h*h)**len(a & b) * h**len(a ^ b)
                       / 2**(len(a)+len(b)))
        values = []
        for noise in product((-1, 1), repeat=len(edges)):
            w = {e: (x+h)/2 for e, x in zip(edges, noise)}
            t = F(0)
            for c in group:
                val = F(1)
                for e in c:
                    val *= w[e]
                t += val
            values.append(t)
        assert sum(values)/len(values) == mean
        assert sum(x*x for x in values)/len(values) == second
        p += 1
    print(p, "cycle moment pairs verified by enumeration")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python with assertions enabled.")
    if sys.argv[1:] == ["--csv"]:
        check_examples(True)
    elif len(sys.argv) == 1:
        check_examples(False)
        check_levels()
        check_cycles()
    else:
        raise SystemExit("usage: python check.py [--csv]")
