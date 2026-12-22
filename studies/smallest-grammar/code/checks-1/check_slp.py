"""Differential tests and exact checks on strings too large to materialize.

The comparison mode reconstructs each level for small test strings only. The large
tests compare the original and new grammars by exact invariants over all prefixes.
"""
from collections import Counter
from itertools import product
from random import Random
import json

import on_slp

stats = Counter()


def unpack(grammar, cap=100000):
    words = []
    for row in grammar:
        t = []
        for x in row:
            if x < 0:
                t.append(-x-1)
            else:
                assert x < len(words)
                t.extend(words[x])
            assert len(t) <= cap
        words.append(tuple(t))
    return words[-1]


class Compare:
    def count(self, rules, active, rank, counts, w):
        t = unpack(rules)
        observed = Counter()
        for i in range(len(t)):
            for h in range(i+3,min(i+w,len(t))+1):
                piece = t[i:h]
                if set(piece) <= active:
                    observed[piece] += 1
                else:
                    break
        assert observed == counts
        self.active, self.rank = active, rank
        stats["expanded_tuple_occurrences"] += sum(observed.values())

    def step(self,j,u,before,sizes,interim,runs,after,groups):
        raw = unpack(before)
        mid = unpack(interim)
        out = unpack(after)
        # Rebuild the full partitions directly using no pop operations.
        i = 0
        ref = []
        while i < len(raw):
            start = i
            i += 1
            if sizes[raw[start]] <= u:
                while i < len(raw) and raw[i] == raw[start]:
                    i += 1
            ref.append((raw[start],i-start))
        assert ref == [runs[x] for x in mid]
        active, rank = self.active, self.rank
        expected = []
        i = 0
        while i < len(mid):
            end = i+1
            if mid[i] in active:
                while end < len(mid) and mid[end] in active:
                    end += 1
            cuts = [i]
            for k in range(i+1,end-1):
                if rank[mid[k]] == min(rank[u] for u in mid[k-1:k+2]):
                    cuts.append(k)
            cuts.append(end)
            expected += [mid[a:b] for a,b in zip(cuts,cuts[1:])]
            i = end
        assert expected == [groups[x] for x in out]
        stats["levels"] += 1
        stats["run_cores"] += len(interim)-1
        stats["group_cores"] += len(after)-1


def check_small(grammar):
    v = Compare()
    before = unpack(grammar)
    result = on_slp.recompress(grammar,accept_original=False,audit=v.count,compare=v.step)
    assert unpack(result.rules) == before and result.n == len(before)
    stats["small_grammars"] += 1


def binary_grammar(t, rng, skew=0):
    book, rules = {}, []
    def visit(seq):
        if len(seq) == 1:
            return -seq[0]-1
        if seq not in book:
            split = 1 if skew<0 else (len(seq)-1 if skew>0 else rng.randrange(1,len(seq)))
            r = visit(seq[:split]),visit(seq[split:])
            book[seq] = len(rules)
            rules.append(r)
        return book[seq]
    x = visit(t)
    return rules if x >= 0 else [(x,)]


def sign(x):
    """Exact sign of a + b sqrt(5) by integral comparisons."""
    a,b = x
    if b == 0:
        return (a>0)-(a<0)
    if b < 0:
        return -sign((-a,-b))
    if a >= 0:
        return 1
    return (5*b*b>a*a)-(5*b*b<a*a)


def plus(u,v):
    return u[0]+v[0],u[1]+v[1]


def larger(u,v):
    return sign((u[0]-v[0],u[1]-v[1])) > 0


def fibonacci_invariant(grammar):
    """Certify #ones(prefix i) = floor((i+1)(3-sqrt(5))/2) for every i."""
    result = []
    zero = (0,0)
    for row in grammar:
        total = low = high = zero
        n = 0
        for x in row:
            if x >= 0:
                length,delta,minimum,maximum = result[x]
            else:
                assert x in (-1,-2)
                delta = (-3 if x == -1 else -1,1)
                length = 1
                minimum, maximum = (zero,delta) if larger(delta,zero) else (delta,zero)
            if larger(low,plus(total,minimum)):
                low = plus(total,minimum)
            if larger(plus(total,maximum),high):
                high = plus(total,maximum)
            total = plus(total,delta)
            n += length
        result.append((n,total,low,high))
    n,_,low,high = result[-1]
    assert larger(low,(1,-1)) and not larger(high,(3,-1))
    return n


def periodic_invariant(grammar, period):
    p = len(period)
    result = []
    for row in grammar:
        n, offset = 0,set(range(p))
        for x in row:
            if x >= 0:
                size, valid = result[x]
            else:
                size, valid = 1,{i for i,c in enumerate(period) if c == -x-1}
            offset = {i for i in offset if (i+n)%p in valid}
            n += size
        result.append((n,offset))
    n,offset = result[-1]
    assert 0 in offset
    return n


def huge():
    examples = {}
    fib = [(-1,),(-1,-2)]+[(i-1,i-2) for i in range(2,80)]
    period = (0,1,2,4,0,1,3)
    periodic = [tuple(-x-1 for x in period)]+[(i,i) for i in range(120)]
    unary = [(-1,-1)]+[(i,i) for i in range(511)]
    for name,g,verify in (
        ("fibonacci",fib,fibonacci_invariant),
        ("periodic",periodic,lambda g:periodic_invariant(g,period)),
        ("unary",unary,lambda g:periodic_invariant(g,(0,)))):
        result = on_slp.recompress(g,accept_original=False)
        assert verify(result.rules) == verify(g) == result.n
        examples[name] = {"length":result.n,"input_cost":sum(map(len,g)),
                          "reconstructed_cost":result.cost,"peak_working_rhs":result.peak_rhs}
    return examples


if __name__ == "__main__":
    r = Random(732378)
    for n in range(1,9):
        for t in product(range(2),repeat=n):
            check_small(binary_grammar(t,r))
    for _ in range(90):
        t = tuple(r.randrange(8) for _ in range(r.randrange(6,80)))
        t = t[:3] + t*3 + t[-3:]
        check_small(binary_grammar(t,r))
    for skew in (-1,1):
        check_small(binary_grammar(tuple(range(87))*2,r,skew))
    for t in ((0,1,2,3,2,1,2,1),(0,1,0),(0,),(0,0,1,0,0)):
        check_small([tuple(-x-1 for x in t)] + [(i,i) for i in range(8)])
    assert stats["run_cores"] and stats["group_cores"]
    print(json.dumps({"finite":dict(stats), "large_exact":huge()},indent=2))
