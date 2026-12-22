"""A lower bound for the direct digit construction, not for all compressors.

Run with python -B check_stride.py. The largest strings stay compressed.
Exact run-length decoding uses neither a suffix array nor the parser.
"""
import json
from random import Random

import sgp
import on_slp


def nonzero(q, k):
    count = 0
    while q:
        q, rem = divmod(q, k)
        count += rem != 0
    return count


def make_grammar(r, d):
    rules = []

    def define(*x):
        rules.append(x)
        return len(rules)-1

    a, b = -1, -2
    v = a
    for bit in bin(d)[3:]:
        v = define(v, v)
        if bit == '1':
            v = define(v, a)
    start = []
    for _ in range(r):
        v = define(v, a)
        start += [b, v]
    define(*start)
    assert sum(map(len, rules)) <= 8*r
    return rules


def gap_decode(rules, r, d):
    # Each pair stores the lengths before consecutive b's, then the final tail.
    records = []
    for j, row in enumerate(rules):
        gaps, tail = [], 0
        for x in row:
            assert -2 <= x < j
            g, t = records[x] if x >= 0 else (((), 1) if x == -1 else ((0,), 0))
            if not g:
                tail += t
            else:
                gaps.append(tail + g[0])
                gaps.extend(g[1:])
                tail = t
            assert len(gaps) <= r
        records.append((tuple(gaps), tail))
    assert records[-1] == ((0, *range(d+1,d+r)), d+r)
    return {tail:len(row) for (g,tail),row in zip(records,rules) if not g}


def check(r,d):
    original = make_grammar(r,d)
    gap_decode(original,r,d)
    n = r*(1+d) + r*(r+1)//2
    out = on_slp.recompress(original,accept_original=False)
    assert out.n == n
    assert out.b in (2,3,4)
    K = (3**out.b+2**out.b-1)//(2**out.b)
    group_costs = gap_decode(out.rules,r,d)
    expected = {d+i: nonzero(d+i,K) for i in range(1,r+1)}
    assert min(expected.values()) >= 2
    assert all(group_costs[x] == length for x,length in expected.items())
    if r <= 12:
        t = b"".join(b"\1" + b"\0"*(d+i) for i in range(1,r+1))
        for stride,k in ((2,3),(3,4),(4,6)):
            g = sgp.compress(t,b=stride,literal=False)
            pure = gap_decode(g.rules,r,d)
            assert all(pure[x] == nonzero(x,k) for x in expected)
    return dict(r=r,d=d,n=n,small=sum(map(len,original)),reconstructed=out.cost,
                winning_stride=out.b,winning_base=K,digits=sum(expected.values()),
                min_totals=min(sum(nonzero(x,k) for x in expected) for k in (3,4,6)))


def find_d(r):
    rng = Random(r+331)
    for _ in range(10000):
        d = (1<<r)+rng.getrandbits(r)
        if all(nonzero(d+i,k)>=max(2,r//8) for k in [3,4,6] for i in range(1,r+1)):
            return d
    raise AssertionError(r)


if __name__ == "__main__":
    print(json.dumps([check(r,find_d(r)) for r in (9,32,64,128,192)],indent=2))
