"""Independent checks of public selections and simultaneous seed scoring."""
from collections import Counter
from itertools import product
from random import Random

import deterministic as d
import public_tables as p
import spectrum as c
from direct_spectrum import Cursor,literal_spectrum,literal_base,reconstruct_public
import initial as init


def slow_orders(records,R):
    items = sorted(set(records))
    weights = {x:1 for x in items}
    hits = {x:0 for x in items}
    for j in range(R):
        left = set(items)
        wins = set()
        while left:
            candidates = sorted({x for E in left for x in E})
            name = next(x for x in candidates if
                        sum((len(E)*(x == E[0])-1)*weights[E] for E in left if x in E) <= 0)
            wins.update(E for E in left if E[0]==name)
            left = {E for E in left if name not in E}
        r = len(items[0])
        assert r*sum(weights[x] for x in wins) <= sum(weights.values())
        for E in wins:
            weights[E] *= 2
            hits[E] |= 1 << j
    return hits


def check_rounds():
    rnd = Random(1727)
    total = 0
    for r in range(1,7):
        for size in (1,5,12,25):
            rows = [tuple(rnd.sample(range(9),r)) for _ in range(size)]
            assert p.orders(rows,24) == slow_orders(rows,24)
            total += 1
    print({'full priority comparisons':total})


def check_colors():
    rnd = Random(27171)
    total = 0
    for L,B in ((8,2),(9,4),(11,8),(16,2),(18,4)):
        m = 32*L*B
        entries = range(m+m//2)
        blocks = [rnd.sample(entries,m) for _ in range(9)]
        colors = p.balanced_colors(entries,blocks,L,B)
        assert min(min(Counter(colors[x] for x in line)[c] for c in range(B))
                   for line in blocks) >= L
        total += sum(map(len,blocks))
    for u in (2048,8192):
        L,B,r,R = p.parameters(24*u+1,u)
        assert B > 1
        line = [j%(u+1) for j in range(3*u)]
        colors = p.balanced_colors(set(line),p.tiles([line],u),L,B)
        rec = list(p.records(line,u,colors,r))
        assert len(rec)==2*(2*u+1)
        for i,E in rec:
            assert len(E)==r==len(set(E)) and line[i]==E[0]
            assert len(set(colors[x] for x in E))==1
    print({'colored incidences':total,'large u endpoint records':2*(2*2048+1)+2*(2*8192+1)})


def check_cover():
    rnd = Random(4190)
    total = Counter()
    for u in (1,2,4,8):
        n = 25*u
        text = tuple(rnd.randrange(1,4) for _ in range(n))
        for m in (24*u,30*u):
            pop = d.padded(text,u)
            v = list(literal_spectrum(text,m))
            other = v+v[::3]+v[:2]
            rnd.shuffle(other)
            a,b = (p.Public(max(n,m+1),u,m,rep) for rep in (pop,other))
            assert (a.hits,a.color)==(b.hits,b.color)
            for seed in range(a.R):
                line = a.seqs[0]
                selected = set(a.selected(0,seed)[0])
                starts = set(j-2*u for j in selected)
                for t in range(2*u,len(line)-4*u):
                    if all(x >= 0 for x in line[t:t+2*u]):
                        assert not starts.isdisjoint(range(t,t+2*u))
                        total['covered lists'] += 1
                total['selection trials'] += 1
    print(dict(total))


def check_bases():
    rnd = Random(179)
    total = Counter()
    for size in range(1,25):
        t = tuple(rnd.randrange(1,size+1) for _ in range(size))
        assert d.decode(d.encode(t)) == reconstruct_public(d.encode(t)) == t
        total['literal texts'] += 1
    words = [(1,)*45, (1,2)*19, tuple(range(1,47)), (1,1,1,2)*20,
             tuple(x for i in range(2,24) for x in (i,1,i,1,1,1))]
    for n in (25,49,97,138):
        for sigma in (2,5,7,8,9,11,20):
            words.append(tuple(rnd.randint(1,sigma) for _ in range(n)))
    for text in words:
        writer = c.Writer()
        init.write_base(writer,text)
        data = bytes(writer.data)
        cursor = Cursor(data)
        def compare(k,words):
            assert words == literal_spectrum(text,k)
            total['base spectra'] += 1
        truth = literal_base(cursor,compare)
        assert cursor.at == writer.size
        inp = c.Reader(data)
        assert set(init.read_base(inp))==truth
        inp.finish()
        for k in range(1,24):
            for mid,left,right in init.sides(literal_spectrum(text,k)):
                a,b = len(left),len(right)
                how = 'forced' if min(a,b)==1 else 'dense' if a*b<=4*(a+b) else 'sparse'
                total[how] += 1
    assert all(total[mode] > 0 for mode in ('forced','dense','sparse'))
    print(dict(total))


def check_costs():
    rnd = Random(14802)
    total = Counter()
    words = [(1,)*97,(1,2)*53,(1,2,1,1,2,2,1)*19,tuple(range(1,44))]
    for size in (1,2,3,4,8,13,23):
        block = (1,2)*size+(3,)*size
        words.append(block+(1,)*10+block+(2,)*10+block)
    words.extend(tuple(rnd.randrange(1,3) for j in range(n))
                 for n in (25,27,30,36,42,48,49,70,80,97,115))
    for text in words:
        regular = d.score(text)
        seed = d.choose(text)
        assert regular[seed][1]*len(regular) <= 2*sum(v for b,v in regular.values())
        assert regular[seed][0]*len(regular) <= 2*sum(b for b,v in regular.values())
        targets = {}
        for u,m in c.stages(len(text)):
            targets[m] = literal_spectrum(text,m+6*u)
        def observe(u,m,pub,g,pool):
            size = m+6*u
            assert targets[m] == {entry[i:i+size] for entry in pool for i in range(len(entry)-size+1)}
            total['stages'] += 1

        stats = {}
        stream = d.encode(text,stats)
        assert d.decode(stream,observe)==text
        def confirm(size,actual):
            assert actual == literal_spectrum(text,size)
            total['second decoder stages'] += 1
        assert reconstruct_public(stream,confirm)==text
        assert list(regular[seed]) == [stats['regular'],stats['volume']]
        assert seed == stats['seed']
        total['texts'] += 1
        total['nonzero regular costs'] += bool(stats['regular'])

    for u in (1,2,4):
        m = 24*u
        text = ((1,2,3,2,1)*6+(4,)*3+(1,2,3,2,1)*6+(5,)*3)*u
        scores = d.score_stage(text,u,m)
        pool = d.padded(text,u)
        obj = p.Public(len(text),u,m,pool)
        for i,j in product(range(obj.B),range(obj.R)):
            groups = c.tables(pool,u,m,actual=True,chosen=obj.selected(i,j))
            groups = {k:v for k,v in groups.items() if not k[0]}
            writer = c.Writer()
            c.put_stage(writer,groups,shortcuts=True)
            volume = (2*m-8*u)*sum(len(v.edges) for v in groups.values())
            assert scores[i][j] == (writer.size,volume)
            total['all seed comparisons'] += 1
    print(dict(total))


if __name__ == '__main__':
    check_rounds()
    check_colors()
    check_cover()
    check_bases()
    check_costs()
