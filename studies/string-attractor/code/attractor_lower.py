"""Small, explicit instances for the two lower-bound arguments. Python 3.11+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def set_encoding(m, choices):
    """choices is an iterable of (nonempty collection of elements, integer price)."""
    if m < 1:
        raise ValueError("Positive m required")
    price = {}
    neighbors = [set() for _ in range(m)]
    for group, cost in choices:
        group = frozenset(group)
        if not group:
            continue
        assert group <= set(range(m)) and cost >= 1
        price[group] = min(cost, price.get(group, cost))
        for a, b in combinations(group, 2):
            neighbors[a].add(b)
            neighbors[b].add(a)
    assert set().union(*price) == set(range(m))
    colors = []
    for adj in neighbors:
        used = {colors[j] for j in adj if j < len(colors)}
        colors.append(next(i for i in range(m) if i not in used))
    gap = b"0" * (2*m+1)

    def token(a):
        return b"11" + b"0" * (a+1) + b"11"

    W = [None] * m
    offset = {}
    for i in sorted(range(m), key=colors.__getitem__):
        row = bytearray(token(2*i) + gap)
        for j in sorted(neighbors[i]):
            if colors[j] < colors[i]:
                offset[i, j] = len(row)
                row.extend(W[j])
                row.extend(gap)
        row.extend(token(2*i+1))
        W[i] = bytes(row)
    text = bytearray()
    top = []
    for w in W:
        top.append(len(text))
        text.extend(w)
        text.extend(gap)
    for w in W:
        text.extend(w[1:])
        text.extend(gap)
        text.extend(w[:-1])
        text.extend(gap)
    n = len(text)
    costs = [1] * n
    for start, w in zip(top, W):
        costs[start:start + len(w)] = [n**5] * len(w)
    # Compute the complete children of the two truncated copies directly.
    start = sum(len(w) + len(gap) for w in W)
    for i, w in enumerate(W):
        for left in (1, 0):
            for j in neighbors[i]:
                if (i, j) in offset:
                    a = start + offset[i,j] - left
                    costs[a:a + len(W[j])] = [n**5] * len(W[j])
            start += len(w)-1+len(gap)
    assert start == n
    paid = {}
    for f, c in price.items():
        path = sorted(f, key=colors.__getitem__, reverse=True)
        assert len(path) == len({colors[i] for i in path})
        p = top[path[0]] + sum(offset[u,v] for u,v in zip(path, path[1:]))
        assert p not in paid and costs[p] == n**5
        costs[p] = n*n*c
        paid[p] = (f,c)
    return bytes(text), W, costs, paid, colors



def polylog_encoding(m, groups, *, padding=0):
    """Sections 12 and 13. Unit-cost choices, no duplicate sets.
    Return text, element words, prices, position-to-choice map and sparse cheap marks.
    The guarantee uses ceil(log2(n+2)) >= Delta+1. Padding is explicit.
    """
    if not isinstance(padding,int) or padding<0:
        raise ValueError("Padding must be a nonnegative integer")
    groups={frozenset(g) for g in groups if g}
    if m<1 or set().union(*groups)!=set(range(m)):
        raise ValueError("Choices must cover precisely the ground set")
    T,W,C,P,_=set_encoding(m,[(g,1) for g in sorted(groups,key=lambda a:tuple(sorted(a)))])
    adj=[set() for _ in range(m)]
    for group in groups:
        for i in group:
            adj[i].update(group)
    T+=b'0'*padding
    C.extend([1]*padding)
    n=len(T)
    L=(n+1).bit_length()
    if max(map(len,adj))>L:
        raise ValueError("Increase padding so L >= Delta+1")
    marks={i for i,c in enumerate(C) if c==1 and
           (i in (0,n-1) or C[i-1]!=1 or C[i+1]!=1 or T[i]==49)}
    prices=[1 if c==1 else L**2 if i in P else L**3 for i,c in enumerate(C)]
    return T,W,prices,{i:g for i,(g,_) in P.items()},marks


def patterns(q, t):
    for size in range(min(q,t)+1):
        for a in combinations(range(q),size):
            for b in product((0,1),repeat=size):
                yield tuple(zip(a,b))


def separating_rows(q, t):
    """Each partial assignment of size <= t is extended by some row."""
    missing = list(patterns(q,t))
    rows = []
    while missing:
        row = []
        live = missing
        for j in range(q):
            sums = [0,0]
            compatible = [[],[]]
            for pat in live:
                w = 1 << (t - sum(i > j for i, _ in pat))
                fixed = next((a for i,a in pat if i == j),None)
                for b in (0,1):
                    if fixed is None or b == fixed:
                        sums[b] += w
                        compatible[b].append(pat)
            keep = int(sums[1] > sums[0])
            row.append(keep)
            live = compatible[keep]
        assert len(live) * (1<<t) >= len(missing)
        rows.append(tuple(row))
        done = set(live)
        missing = [x for x in missing if x not in done]
    return rows


def projected_cover(edges, q, t):
    """Each edge is (left vertex, right vertex, projection tuple), vertices disjoint."""
    tests = separating_rows(q,t)
    by_label = {}
    degree = Counter()
    for e,(u,v,proj) in enumerate(edges):
        degree[u] += 1
        degree[v] += 1
        for j,f in enumerate(tests):
            h = e*len(tests)+j
            for i,b in enumerate(proj):
                if f[b]:
                    by_label.setdefault((u,i),set()).add(h)
            for b in range(q):
                if not f[b]:
                    by_label.setdefault((v,b),set()).add(h)
    return len(edges)*len(tests), [(g,degree[u]) for (u,i),g in by_label.items()], tests


DATA = (b"000",b"010")
MARK = b"111"

def bitcode(bits):
    return b"".join(DATA[i] for i in bits)


def bucket(p, a, d):
    x,y = p
    return x[:a] + y[:d-a]


def records(d, seed=None, count=None, specified=None):
    """Return text, pairs, and start coordinates of actual markers and appended words."""
    r = Random(seed)
    b = d+1
    if specified is None:
        if count is None:
            count = 128 * (1<<d) * d
        pairs = [(tuple(r.randrange(2) for _ in range(b)),
                  tuple(r.randrange(2) for _ in range(b))) for _ in range(count)]
    else:
        pairs = list(specified)
    T = bytearray()
    marks, data = [], []
    for x,y in pairs:
        assert len(x)==len(y)==b
        T.extend(bitcode(reversed(x)))
        marks.append(len(T))
        T.extend(MARK)
        T.extend(bitcode(y))
    for word in product((0,1),repeat=d+2):
        data.append(len(T))
        T.extend(bitcode(word))
    return bytes(T), pairs, marks, data
