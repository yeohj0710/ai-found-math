"""Public selections for the deterministic codec.

All priorities depend only on n, u, m and the set of observed length-m words.
The input pool may have arbitrary order, repeated and overlapping entries.
"""
from collections import defaultdict
from heapq import heappop, heappush
from spectrum import periods


def ceilpow(x):
    return 1 << (x-1).bit_length()


def parameters(n,u):
    L = (n+1).bit_length()
    r = min(u,L)
    base = max(1,u//(64*L))
    B = 1 << (base.bit_length()-1)
    R = ceilpow(r*L)
    return L,B,r,R


def rank_windows(pool,lengths):
    """Globally sorted integer names. No words crossing an entry boundary."""
    todo = sorted(set(lengths),reverse=True)
    rows = pool
    width = 1
    result = {}

    def pairing(rows,gap):
        if not gap:
            return rows
        pairs = [list(zip(a,a[gap:])) for a in rows]
        order = sorted({pair for a in pairs for pair in a})
        rank = {pair:i for i,pair in enumerate(order)}
        return [[rank[p] for p in a] for a in pairs]

    while todo:
        while todo and todo[-1] < 2*width:
            d = todo.pop()
            assert d >= width
            result[d] = pairing(rows,d-width)
        if todo:
            rows = pairing(rows,width)
            width *= 2
    return result


def witnesses(ranks,u,m):
    """Return the lexicographically specified public witnesses as name lists."""
    h = 5*u
    chosen = {}
    sequences = []
    for row,full in enumerate(ranks[4*u]):
        per = periods(ranks[2*u][row],u)
        seq = [name if not v else -1 for name,v in zip(full,per)]
        sequences.append(seq)
        keys = ranks[h][row]
        for i,value in enumerate(ranks[m][row]):
            x = keys[i+h]
            if x not in chosen or value < chosen[x][0]:
                chosen[x] = value,row,i
    assert len(chosen) == 1+max(max(r) for r in ranks[h])
    done = set()
    result = []
    for x in sorted(chosen):
        if x in done:
            continue
        _,row,i = chosen[x]
        result.append(sequences[row][i:i+m-4*u+1])
        done.update(ranks[h][row][i:i+m-h+1])
    return sequences,result


def tiles(witnesses,u):
    size = u//2
    return [seq[i:i+size] for seq in witnesses for i in range(0,len(seq)-size+1,size)
            if min(seq[i:i+size]) >= 0]


def balanced_colors(names, blocks, L, B):
    """Integer estimates of conditional expectations, with fixed rounding."""
    color = {x:0 for x in sorted(names)}
    if B == 1:
        return color
    assert B & (B-1) == 0
    D = 1 << (32*L)
    maxlen = max(map(len,blocks),default=0)
    C = B
    while C > 1:
        def power_table(c):
            table = [D]
            for _ in range(maxlen):
                table.append((c-1)*table[-1]//c)
            return table
        first = power_table(C)
        last = power_table(C*2)
        counts = defaultdict(lambda:[0,0,0])
        incidence = defaultdict(list)
        for i,block in enumerate(blocks):
            for x in block:
                row = counts[i,color[x]]
                row[2] += 1
                incidence[x].append(row)
        for x in color:
            # Cost of choosing zero minus that of choosing one.
            difference = sum((first[a+1]+first[b]-first[a]-first[b+1])*last[f-1]
                             for a,b,f in incidence[x])
            bit = int(difference > 0)
            for row in incidence[x]:
                row[bit] += 1
                row[2] -= 1
            color[x] = color[x]*2+bit
        C //= 2
    for block in blocks:
        counts = [0]*B
        for x in block:
            counts[color[x]] += 1
        assert min(counts) >= L
    return color


def records(seq,u,color,r):
    """Yield (start of designated 4u word, designated-first record)."""
    i = 0
    while i < len(seq):
        if seq[i] < 0:
            i += 1
            continue
        a = i
        by_color = defaultdict(list)
        while i < len(seq) and seq[i] >= 0:
            by_color[color[seq[i]]].append(i)
            i += 1
        if i-a < u:
            continue
        for line in by_color.values():
            for j,t in enumerate(line):
                if t+u <= i:
                    assert j+r <= len(line) and line[j+r-1] < t+u
                    yield t,tuple(seq[y] for y in line[j:j+r])
                if t+1 >= a+u:
                    assert j >= r-1 and line[j-r+1] > t-u
                    yield t,tuple(seq[y] for y in reversed(line[j-r+1:j+1]))


def orders(records,R):
    """Record the wins of each endpoint in R public priority orders."""
    sets = sorted(set(records))
    if not sets:
        return {}
    r = len(sets[0])
    assert all(len(E) == len(set(E)) == r for E in sets)
    if r == 1:
        return {E:(1 << R)-1 for E in sets}
    incidence = defaultdict(list)
    for i,E in enumerate(sets):
        for x in E:
            incidence[x].append(i)
    hits = [0]*len(sets)
    weights = [1]*len(sets)
    for j in range(R):
        balance = {}
        available = []
        for x,rows in incidence.items():
            balance[x] = sum((r*(sets[i][0]==x)-1)*weights[i] for i in rows)
            if balance[x] <= 0:
                heappush(available,x)
        live = bytearray([1])*len(sets)
        remaining = len(sets)
        while remaining:
            x = heappop(available)
            if x not in balance or balance[x] > 0:
                continue
            del balance[x]
            for i in incidence[x]:
                if not live[i]:
                    continue
                live[i] = 0
                remaining -= 1
                E = sets[i]
                for y in E:
                    if y != x:
                        old = balance[y]
                        balance[y] = old+(1-r*(E[0]==y))*weights[i]
                        if old > 0 >= balance[y]:
                            heappush(available,y)
                if x == E[0]:
                    hits[i] |= 1 << j
                    weights[i] *= 2
    return dict(zip(sets,hits))


class Public:
    def __init__(self,n,u,m,pool,extra=()):
        L,B,r,R = parameters(n,u)
        self.u,self.B,self.r,self.R = u,B,r,R
        ranks = rank_windows(pool, (2*u,4*u,5*u,m,*extra))
        self.seqs,covers = witnesses(ranks,u,m)
        self.extra = {d:ranks[d] for d in extra}
        nonshort = {x for line in covers for x in line if x >= 0}
        self.color = balanced_colors(nonshort,tiles(covers,u) if B>1 else [],L,B)
        self.hits = orders((E for seq in covers for t,E in records(seq,u,self.color,r)),R)

    def triggers(self,line):
        """t maps to (color, winning rounds). Color -1 means unconditional."""
        u = self.u
        wins = defaultdict(int)
        for t,E in records(line,u,self.color,self.r):
            wins[t] |= self.hits[E]
        for t in range(2*u,len(line)-2*u):
            if (line[t] < 0) != (line[t-1] < 0):
                yield t,(-1,0)
            elif wins.get(t):
                yield t,(self.color[line[t]],wins[t])

    def selected(self,i,j):
        b,mask = i%self.B,1 << (j%self.R)
        return [[t+2*self.u for t,(x,w) in self.triggers(line) if x < 0 or x==b and w&mask]
                for line in self.seqs]
