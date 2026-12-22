"""Checks two distinct decoders, their intermediate spectra, and boundary cases."""
from collections import Counter
from itertools import product
from random import Random

import spectrum as c
import direct_spectrum as independent


def words():
    rnd = Random(10117)
    for n in (1,2,3,7,16,23,24,25,26,29,30,31,35,36,37,41,42,43,47,48,49,53,59,60,61,71,72,73,83,84,85,95,96,97):
        yield tuple(rnd.randint(1,min(4,n)) for _ in range(n))
    for n in (25,48,73,97,129):
        for v in (1,2,3,4,5):
            yield tuple(1+i%v for i in range(n))
    for u in (1,2,4):
        for r in (8*u-1,8*u,8*u+1,30*u,30*u+1,31*u,31*u+1):
            yield (3,1,3)+(2,)*r+(4,4,4)
            if u > 1:
                yield (4,3,4)+tuple((i%u)+1 for i in range(r))+(5,3,3)
    for v in (1,2,3,4):
        unit = tuple(range(1,v+1))
        x = unit*10
        yield x+(8,)+x+(9,)+x+(8,)+x
    for h in range(1,8):
        yield tuple(1+(i.bit_count()%2) for i in range(25+h*12))
    for n in (25,47,49,89,110):
        yield tuple(range(1,n+1))
    for _ in range(10):
        yield tuple(x for j in range(5) for x in [rnd.randrange(1,4)]*rnd.randrange(2,23))


def check_both():
    total = Counter()
    rnd = Random(70125)
    for i,text in enumerate(words()):
        prime = c.modulus(len(text))
        seed = [(0,)*8,(0,)*6+(1,0),tuple(rnd.randrange(prime) for _ in range(8))][i%3]
        stats = {}
        bits = c.encode(text,seed,stats)
        assert len(bits) == (stats['bits']+7)//8
        truth = {}
        for u,m in c.stages(len(text)):
            truth[m+6*u] = independent.literal_spectrum(text,m+6*u)

        def check_pool(u,m,groups,pool):
            size = m+6*u
            assert {w[j:j+size] for w in pool for j in range(len(w)+1-size)} == truth[size]
            assert c.shape(groups) == independent.labels(
                independent.literal_spectrum(text,m), u, prime, seed)
            total['pool stages'] += 1

        def check_explicit(size,actual):
            assert actual == truth[size]
            total['literal stages'] += 1

        assert c.decode(bits, check_pool) == text
        assert independent.reconstruct(bits,check_explicit) == text
        total['words'] += 1
    print(dict(total))


def check_rotations():
    total = Counter()
    for u in (1,2,4):
        for word in product((1,2),repeat=4*u):
            half,full = c.names([word],u)
            v, = c.periods(half[0],u)
            assert v == independent.period_of(word,u)
            total['4u windows'] += 1
    for length in range(1,14):
        for word in product((1,2),repeat=length):
            if any(word == word[:d]*(length//d) for d in range(1,length) if length%d == 0):
                continue
            assert c.necklace(word) == independent.cyclic_label(word,length)
            total['primitive words'] += 1
    print(dict(total))


def check_masks():
    total = 0
    for sizes in ((2,2),(2,3),(3,3),(2,2,2),(2,2,3)):
        coords = list(product(*(range(d) for d in sizes)))
        distinct = set()
        for bitmap in range(1,2**len(coords)):
            points = {x for i,x in enumerate(coords) if bitmap >> i & 1}
            out = c.Writer()
            c.put_tree(out,sizes,points)
            identity = out.size,bytes(out.data)
            assert identity not in distinct
            distinct.add(identity)
            inp = independent.Cursor(identity[1])
            assert inp.leaves(*sizes) == points
            assert inp.at == identity[0]
            total += 1
    print({'nonempty mask trees':total})


if __name__ == '__main__':
    check_rotations()
    check_masks()
    check_both()
