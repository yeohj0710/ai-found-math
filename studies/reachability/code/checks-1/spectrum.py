"""Exact spectrum codec for positive integer words. Research reference, trusted inputs.

encode and decode share only the bit stream. No attractor, LP, alphabet list, or
occurrence positions are passed to decode. A prescribed seed tests correctness.
A uniform seed gives the expected bounds. Do not enumerate all seeds in practice.
"""

from collections import defaultdict, deque
from itertools import product
from math import isqrt
from secrets import randbelow

BASE = 24


class Writer:
    def __init__(self):
        self.data = bytearray()
        self.size = 0

    def put(self, value, width):
        assert 0 <= value < 1 << width
        for i in range(width-1, -1, -1):
            if not self.size % 8:
                self.data.append(0)
            self.data[-1] |= ((value >> i) & 1) << (7-self.size % 8)
            self.size += 1

    def positive(self, value):
        assert value >= 1
        self.put(value, 2*value.bit_length()-1)


class Reader:
    def __init__(self, data):
        self.data = data
        self.size = 0

    def get(self, width):
        value = 0
        for _ in range(width):
            i = self.size
            value = 2*value + ((self.data[i//8] >> (7-i % 8)) & 1)
            self.size += 1
        return value

    def positive(self):
        zeros = 0
        while not self.get(1):
            zeros += 1
        return (1 << zeros) | self.get(zeros)

    def finish(self):
        padding = (-self.size) % 8
        if self.get(padding) or self.size != len(self.data)*8:
            raise ValueError("Unexpected trailing data")


def modulus(n):
    limit = 4*n
    sieve = bytearray([1]) * (limit+1)
    for a in range(2, isqrt(limit)+1):
        if sieve[a]:
            sieve[a*a::a] = bytes((limit-a*a)//a+1)
    return sieve.index(1, 2*n+1)


def priority(x, prime, seed):
    value = 0
    for a in seed:
        value = (value*x+a) % prime
    return value, x


def stages(n):
    u = 1
    while BASE*u < n:
        for a in (24, 30, 36, 42):
            m = a*u
            if m >= n:
                return
            yield u, m
        u *= 2


def spectrum(text, length):
    padding = (0,)*length
    data = padding + text + padding
    return sorted({data[i:i+length] for i in range(len(data)-length+1)})


def names(pool, u):
    """Lexicographic names of valid 2u and 4u windows, with no pool joins."""
    row = pool
    width = 1
    while width <= 2*u:
        pairs = [list(zip(a, a[width:])) for a in row]
        order = sorted(set(p for seq in pairs for p in seq))
        ranks = {p:i for i,p in enumerate(order)}
        new = [[ranks[p] for p in seq] for seq in pairs]
        if width == 2*u:
            return row, new
        width *= 2
        row = new
    raise AssertionError("u must be a positive power of two")


def periods(half, u):
    """Least period if <=u, zero otherwise, for each full 4u window."""
    bound = len(half)-2*u
    answer = [0]*bound
    nearest = {}
    for i in range(len(half)-1, -1, -1):
        key = half[i]
        step = nearest.get(key, i+u+1)-i
        nearest[key] = i
        if i < bound and step <= u and half[i+2*u-step] == half[i+2*u]:
            answer[i] = step
    return answer


def anchors(period, full, u, prime, seed):
    """Return anchor centers with complete 8u cores in this pool entry."""
    selected = set()
    minima = deque()
    last_short = -1
    for i,v in enumerate(period):
        if i and bool(v) != bool(period[i-1]):
            selected.add(i)
        if v:
            minima.clear()
            last_short = i
            continue
        rank = priority(full[i], prime, seed)
        while minima and minima[-1][0] >= rank:
            minima.pop()
        minima.append((rank,i))
        while minima[0][1] <= i-u:
            minima.popleft()
        if i-last_short >= u and minima[0][1] in (i-u+1, i):
            selected.add(minima[0][1])
    return sorted(t+2*u for t in selected if 2*u <= t < len(period)-2*u)


def necklace(block):
    """Canonical rotation of a primitive period and phase of block[0]."""
    v = len(block)
    if v == 1:
        return block, 0
    row = block
    step = 1
    while step < v:
        pairs = list(zip(row, row[step:]+row[:step]))
        order = {x:i for i,x in enumerate(sorted(set(pairs)))}
        row = [order[x] for x in pairs]
        step *= 2
    a = row.index(0)
    return block[a:]+block[:a], (-a) % v


def runs(text, period, u):
    """Maximal periodic intervals of length at least 8u in this entry."""
    i = 0
    while i < len(period):
        if not period[i]:
            i += 1
            continue
        a,v = i,period[i]
        while i < len(period) and period[i]:
            assert v == period[i]
            i += 1
        b = i+4*u-1
        if b-a >= 8*u:
            core, phase = necklace(text[a:a+v])
            yield a,b,core,phase


class Group:
    def __init__(self):
        self.left = set()
        self.right = set()
        self.long_left = set()
        self.long_right = set()
        self.edges = set()

    def lists(self):
        left = sorted(self.left, key=lambda p:(p[0],p[1][::-1]))
        right = sorted(self.right)
        return left,right


def tables(pool, u, m, prime=None, seed=None, actual=False, chosen=None):
    """Read endpoint labels from old words. Only the encoder sets actual."""
    b, target = m-8*u, m+6*u
    groups = defaultdict(Group)
    halves, full = names(pool, u)
    for row,(word,half,nms) in enumerate(zip(pool, halves, full)):
        period = periods(half, u)
        centers = anchors(period,nms,u,prime,seed) if chosen is None else chosen[row]
        for j in centers:
            a,e = j-4*u,j+4*u
            if a < b and e+b > len(word):
                continue
            group = groups[0,word[a:e]]
            if a >= b:
                left = (0,word[a-b:a])
                group.left.add(left)
            if e+b <= len(word):
                right = (0,word[e:e+b])
                group.right.add(right)
            if actual:
                assert a >= b and e+b <= len(word)
                group.edges.add((left,right,0))
        for a,e,core,phase in runs(word,period,u):
            if a < b and e+b > len(word):
                continue
            v = len(core)
            group = groups[1,core]
            if a >= b:
                left = (phase,word[a-b:a])
                assert left[1][-1] != core[(phase-1)%v]
                group.left.add(left)
            if e+b <= len(word):
                right = ((phase+e-a)%v,word[e:e+b])
                assert right[1][0] != core[right[0]]
                group.right.add(right)
            if actual:
                if e-a >= target+v:
                    if a >= b:
                        group.long_left.add(left)
                    if e+b <= len(word):
                        group.long_right.add(right)
                else:
                    assert a >= b and e+b <= len(word)
                    group.edges.add((left,right,(e-a)//v))
    return groups


def encoder_tables(text,u,m,prime,seed):
    pad = (0,)*(128*u)
    return tables([pad+text+pad], u,m,prime,seed,actual=True)


def shape(groups):
    return {key:grp.lists() for key,grp in groups.items()}


def put_tree(out, dims, points):
    """Simultaneous dyadic subdivisions in two or three coordinates."""
    rank = len(dims)
    assert points and all(v >= 1 for v in dims)
    depth = (max(dims)-1).bit_length()
    levels = []
    for _ in range(depth):
        masks = defaultdict(int)
        for point in points:
            parent = tuple(x >> 1 for x in point)
            child = sum((x & 1)<<i for i,x in enumerate(point))
            masks[parent] |= 1 << child
        levels.append(masks)
        points = masks.keys()
    assert list(points) == [(0,)*rank]
    for masks in reversed(levels):
        for parent in sorted(masks):
            out.put(masks[parent],1 << rank)


def get_tree(inp, dims):
    rank = len(dims)
    depth = (max(dims)-1).bit_length()
    here = [(0,)*rank]
    for _ in range(depth):
        below = []
        for parent in sorted(here):
            mask = inp.get(1 << rank)
            assert mask
            for j in range(1 << rank):
                if mask >> j & 1:
                    below.append(tuple(2*x+((j>>i)&1) for i,x in enumerate(parent)))
        here = below
    assert all(all(0 <= x < d for x,d in zip(point,dims)) for point in here)
    return here


def put_stage(out, groups, shortcuts=False):
    runs_here = [g for (p,C),g in groups.items() if p and C!=(0,)]
    shorter = any(g.edges for g in runs_here)
    if shortcuts and runs_here:
        out.put(int(shorter),1)
    for key in sorted(groups):
        periodic,core = key
        g = groups[key]
        left,right = g.lists()
        if shortcuts and not periodic and min(len(left),len(right))==1:
            continue
        if shortcuts and periodic and (core==(0,) or not shorter):
            assert not g.edges and g.left==g.long_left and g.right==g.long_right
            continue
        if periodic:
            used_l = {l for l,r,q in g.edges}
            used_r = {r for l,r,q in g.edges}
            for labels,used,longs in ((left,used_l,g.long_left),(right,used_r,g.long_right)):
                for label in labels:
                    code = int(label in used)+2*int(label in longs)
                    assert code
                    out.put(code,2)
            left = [l for l in left if l in used_l]
            right = [r for r in right if r in used_r]
            if not left:
                assert not right and not g.edges
                continue
            qmax = max(q for l,r,q in g.edges)
            out.positive(qmax)
        ix = {l:i for i,l in enumerate(left)}
        iy = {r:i for i,r in enumerate(right)}
        dims = (len(left),len(right))
        if periodic:
            put_tree(out,dims+(qmax+1,),{(ix[l],iy[r],q) for l,r,q in g.edges})
        else:
            put_tree(out,dims,{(ix[l],iy[r]) for l,r,q in g.edges})


def repeat(core, start, size):
    v = len(core)
    start %= v
    return (core*((size+start+v-1)//v))[start:start+size]


def get_stage(inp, groups, u, m, shortcuts=False):
    """Output an explicit pool whose length-(m+6u) spectrum is the new one."""
    target = m+6*u
    pool = [(0,)*target]
    has_other = any(p and C!=(0,) for p,C in groups)
    shorter = inp.get(1) if shortcuts and has_other else False
    for key in sorted(groups):
        periodic,core = key
        left,right = groups[key].lists()
        if not periodic:
            if shortcuts and min(len(left),len(right))==1:
                edges = product(range(len(left)),range(len(right)))
            else:
                edges = get_tree(inp,(len(left),len(right)))
            for i,j in edges:
                pool.append(left[i][1]+core+right[j][1])
            continue
        v = len(core)
        active = [[],[]]
        for side,labels in enumerate((left,right)):
            for phase,word in labels:
                code = 2 if shortcuts and (core==(0,) or not shorter) else inp.get(2)
                assert code
                if code & 1:
                    active[side].append((phase,word))
                if code & 2:
                    size = target+v
                    if side:
                        pool.append(repeat(core,phase-size,size)+word)
                    else:
                        pool.append(word+repeat(core,phase,size))
        left,right = active
        if not left:
            assert not right
            continue
        qmax = inp.positive()
        for i,j,q in get_tree(inp,(len(left),len(right),qmax+1)):
            a,L = left[i]
            e,R = right[j]
            size = v*q+(e-a)%v
            assert 8*u <= size < target+v
            pool.append(L+repeat(core,a,size)+R)
    return pool


def encode(text, seed=None, stats=None):
    text = tuple(text)
    n = len(text)
    if not n or any(not isinstance(c,int) or not 1 <= c <= n for c in text):
        raise ValueError("Expected n >= 1 and symbols in 1..n")
    out = Writer()
    out.positive(n)
    if n <= BASE:
        for c in text:
            out.put(c,n.bit_length())
    else:
        prime = modulus(n)
        seed = tuple(randbelow(prime) for _ in range(8)) if seed is None else tuple(seed)
        assert len(seed) == 8 and all(0 <= a < prime for a in seed)
        for a in seed:
            out.put(a,(prime-1).bit_length())
        pool = spectrum(text,BASE)
        out.positive(len(pool))
        for word in pool:
            for c in word:
                out.put(c,n.bit_length())
        if stats is not None:
            stats["base_bits"] = out.size
            stats["stages"] = []
        for u,m in stages(n):
            start = out.size
            groups = encoder_tables(text,u,m,prime,seed)
            put_stage(out,groups)
            if stats is not None:
                stats["stages"].append((u,m,out.size-start))
    if stats is not None:
        stats["bits"] = out.size
    return bytes(out.data)


def decode(data, observe=None):
    inp = Reader(data)
    n = inp.positive()
    if n <= BASE:
        answer = tuple(inp.get(n.bit_length()) for _ in range(n))
        inp.finish()
        return answer
    prime = modulus(n)
    seed = tuple(inp.get((prime-1).bit_length()) for _ in range(8))
    pool = [tuple(inp.get(n.bit_length()) for _ in range(BASE)) for _ in range(inp.positive())]
    for u,m in stages(n):
        groups = tables(pool,u,m,prime,seed)
        pool = get_stage(inp,groups,u,m)
        if observe is not None:
            observe(u,m,groups,pool)
    inp.finish()
    for word in pool:
        run = 0
        for j,c in enumerate(word):
            run = run+1 if c else 0
            if run == n:
                return word[j+1-n:j+1]
    raise ValueError("No unpadded output")


def shortest(text, seeds):
    """Deterministically minimize the byte count over any nonempty seed list."""
    return min((encode(text,s) for s in seeds),key=lambda b:(len(b),b))


def all_seeds(n):
    """Exhaustive polynomial search used for an existence guarantee only."""
    return product(range(modulus(n)),repeat=8)
