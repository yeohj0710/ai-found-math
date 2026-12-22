"""Simultaneous cost comparison for the public, deterministic spectrum codec.

The binary format here has a different seed field from spectrum.py.
Run on trusted test data. This Python implementation favors direct checks.
"""
from collections import defaultdict
from spectrum import BASE, Reader, Writer, stages, tables, put_stage, get_stage
from public_tables import Public, parameters, ceilpow, rank_windows
from initial import write_base, read_base


def seed_shape(n):
    length = (n+1).bit_length()
    return max((parameters(n,u)[1] for u,m in stages(n)),default=1),ceilpow(length**2)


def regular_cost(pairs):
    """All two-axis mask bits for one group, using only ranks."""
    left = {a:i for i,a in enumerate(sorted({x for x,y in pairs}))}
    right = {b:i for i,b in enumerate(sorted({y for x,y in pairs}))}
    if min(len(left),len(right))==1:
        return 0
    count = max(len(left),len(right))
    cells = {(left[a],right[b]) for a,b in pairs}
    result = 0
    while count > 1:
        cells = {(x//2,y//2) for x,y in cells}
        result += 4*len(cells)
        count = (count+1)//2
    return result


def padded(text,u):
    border = (0,)*(128*u)
    return [border+text+border]


def score_stage(text,u,m):
    """Regular bit cost and decoded pool volume, for every local seed."""
    b = m-8*u
    pool = padded(text,u)
    n = len(text)
    tab = Public(n,u,m,pool,(8*u,b))
    word, = pool
    backward, = rank_windows([word[::-1]],(b,))[b]
    right, = tab.extra[b]
    centers, = tab.extra[8*u]
    relations = defaultdict(set)
    trigger = {}
    for t,condition in tab.triggers(tab.seqs[0]):
        a,e = t-2*u,t+6*u
        assert a >= b and e+b <= len(word)
        core = centers[a]
        assert trigger.setdefault(core,condition) == condition
        relations[core].add((backward[len(word)-a],right[e]))
    B,R = tab.B,tab.R
    bits = [[0]*R for _ in range(B)]
    space = [[0]*R for _ in range(B)]
    fixed,always = 0,0
    for key,pairs in relations.items():
        c,hit = trigger[key]
        cost = regular_cost(pairs)
        volume = (2*m-8*u)*len(pairs)
        if c == -1:
            fixed += cost
            always += volume
        else:
            for j in range(R):
                if hit >> j & 1:
                    bits[c][j] += cost
                    space[c][j] += volume
    return [[(fixed+bits[i][j],always+space[i][j]) for j in range(R)] for i in range(B)]


def score(text):
    B,R = seed_shape(len(text))
    total = {(i,j):[0,0] for i in range(B) for j in range(R)}
    for u,m in stages(len(text)):
        rows = score_stage(text,u,m)
        for (i,j),values in total.items():
            bits,space = rows[i%len(rows)][j%len(rows[0])]
            values[0] += bits
            values[1] += space
    return total


def choose(text):
    total = score(text)
    volume = sum(size for bits,size in total.values())
    valid = [seed for seed,(bits,size) in total.items() if size*len(total) <= 2*volume]
    return min(valid,key=lambda seed:(*total[seed],seed))


def actual(text,u,m,seed):
    pool = padded(text,u)
    pub = Public(len(text),u,m,pool)
    return tables(pool,u,m,actual=True,chosen=pub.selected(*seed))


def encode(text,stats=None,force=None):
    text = tuple(text)
    n = len(text)
    if not n or any(not isinstance(x,int) or not 1 <= x <= n for x in text):
        raise ValueError("Expected n >= 1 and symbols in 1..n")
    out = Writer()
    out.positive(n)
    if n <= BASE:
        for x in text:
            out.put(x,n.bit_length())
    else:
        seed = choose(text) if force is None else force
        B,R = seed_shape(n)
        out.put(seed[0],B.bit_length()-1)
        out.put(seed[1],R.bit_length()-1)
        write_base(out,text)
        if stats is not None:
            stats.update(seed=seed,header_and_base=out.size,regular=0,volume=0)
        for u,m in stages(n):
            groups = actual(text,u,m,seed)
            if stats is not None:
                tmp = Writer()
                regular = {k:v for k,v in groups.items() if not k[0]}
                put_stage(tmp,regular,shortcuts=True)
                stats['regular'] += tmp.size
                stats['volume'] += sum(len(g.edges)*(2*m-8*u) for g in regular.values())
            put_stage(out,groups,shortcuts=True)
    if stats is not None:
        stats['bits'] = out.size
    return bytes(out.data)


def decode(data,observe=None):
    inp = Reader(data)
    n = inp.positive()
    if n <= BASE:
        result = tuple(inp.get(n.bit_length()) for _ in range(n))
        inp.finish()
        return result
    B,R = seed_shape(n)
    seed = inp.get(B.bit_length()-1),inp.get(R.bit_length()-1)
    pool = read_base(inp)
    for u,m in stages(n):
        pub = Public(n,u,m,pool)
        groups = tables(pool,u,m,chosen=pub.selected(*seed))
        pool = get_stage(inp,groups,u,m,shortcuts=True)
        if observe is not None:
            observe(u,m,pub,groups,pool)
    inp.finish()
    for word in pool:
        count = 0
        for j,x in enumerate(word):
            count = count+1 if x else 0
            if count == n:
                return word[j+1-n:j+1]
    raise ValueError("No valid output")
