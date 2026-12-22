"""Test maximal intervals, periodic prefixes and simultaneous unary projections.

All test graphs and arithmetic are local. No outside solver is required.
Use exact integer lengths and enumeration of every possible shift.
Small constants stress the same implications more often than the main ones.
"""
from __future__ import annotations

from collections import Counter,defaultdict
from fractions import Fraction
from itertools import product
import json
from random import Random

stats = Counter()


class Graph:
    """Straight-line rules with one stored value for each vertex."""

    def __init__(self):
        self.raw = []
        self.op = []
        self.cache = {}

    def put(self,w,op):
        key = (w,op)
        if key not in self.cache:
            self.cache[key] = len(self.op)
            self.op.append(op)
            self.raw.append(w)
        return self.cache[key]

    def letter(self,c):
        return self.put(bytes([c]),("t",c))

    def cat(self,a,b):
        return self.put(self.raw[a]+self.raw[b],("c",a,b))

    def rep(self,a,k):
        if k == 1:
            return a
        twice = self.cat(a,a)
        if k == 2:
            return twice
        thrice = self.cat(twice,a)
        if k == 3:
            return thrice
        return self.put(self.raw[a]*k,("p",a,k))

    def spelling(self,text,skew=0,rng=None):
        if len(text) == 1:
            return self.letter(text[0])
        if skew:
            order = text if skew>0 else text[::-1]
            v = self.letter(order[0])
            for x in order[1:]:
                a = self.letter(x)
                v = self.cat(v,a) if skew>0 else self.cat(a,v)
            return v
        m = rng.randrange(1,len(text)) if rng else len(text)//2
        return self.cat(self.spelling(text[:m],rng=rng),self.spelling(text[m:],rng=rng))

    def guard(self,v):
        assert max(self.raw[v]) < 254
        return self.cat(self.cat(self.letter(254),v),self.letter(255))


def canonical(w):
    if w in (w+w)[1:-1]:
        return None
    return min(w[i:]+w[:i] for i in range(len(w)))


def maximal(w,threshold):
    """Independent all-period scan. Coordinates exclude the two guards for starts."""
    result = defaultdict(set)
    n = len(w)
    for p in range(1,(n-2)//threshold+1):
        begin = 0
        for j in range(n-p):
            if w[j] == w[j+p]:
                continue
            if j+p-begin >= threshold*p:
                c = canonical(w[begin:begin+p])
                if c is not None:
                    assert 0<begin<j+p<n
                    result[c].add(w[begin-1:j+p+1])
                    stats["periodic_occurrences"] += 1
            begin = j+1
    return result


def prefix(w,c):
    p = len(c)
    if len(w)<p or (c+c).find(w[:p])<0:
        return 0
    k = p
    while k<len(w) and w[k]==w[k-p]:
        k += 1
    return k


class Unary:
    def __init__(self):
        self.values = {1:None}

    def put(self,target,*parts):
        if target<=1 or target in self.values:
            return
        parts = tuple(x for x in parts if x)
        assert all(x in self.values for x in parts)
        residual = target-sum(parts)
        assert 0<=residual<=514 and all(x<target for x in parts)
        self.values[target] = parts+(1,)*residual

    def check(self,targets):
        lengths = {1:1}
        for y,row in self.values.items():
            if row is None:
                continue
            assert len(row)>=2
            lengths[y]=sum(lengths[x] for x in row)
            assert lengths[y]==y
        assert targets <= lengths.keys()
        return sum(len(row) for row in self.values.values() if row)


def audit(g,root,threshold=16,K=6,slack=3):
    assert K>=6 and slack<=K-1 and threshold>=2*K+2
    w=g.raw[g.guard(root)]
    classes=maximal(w,threshold)
    ordinary=all(op[0] != "p" for op in g.op)
    both,longside,heavy=set(),set(),set()
    measure=Fraction(0)
    number=0
    cost=0
    for c,flanked in sorted(classes.items()):
        p=len(c)
        # Plain character scans for the two orientations of every vertex.
        info = [[prefix(x,c),prefix(x[::-1],c[::-1])] for x in g.raw]
        small=[]
        origins=[]
        for v,op in enumerate(g.op):
            for flip in range(2):
                l=info[v][flip]
                if l<=K*p:
                    continue
                if op[0]=="p":
                    j=op[1]
                    if l>len(g.raw[j]):
                        tag=(v,flip,len(g.raw[j])>=3*p)
                        assert tag not in heavy
                        if (v,flip,not tag[2]) in heavy:
                            stats["two_power_origins"]+=1
                        heavy.add(tag)
                        stats["power_origins"]+=1
                        origins.append((v,flip))
                    continue
                assert op[0]=="c"
                x,y=op[1:] if not flip else op[1:][::-1]
                a=len(g.raw[x])
                if l<=a:
                    assert info[x][flip]==l
                    continue
                if a>=3*p:
                    assert (v,flip) not in heavy
                    heavy.add((v,flip))
                    origins.append((v,flip))
                    assert info[x][flip]==a
                    if l>=a+p:
                        assert info[y][flip]==l-a
                    stats["heavy_origins"]+=1
                else:
                    assert info[y][flip]==l-a and l-a>=3*p
                    small.append((v,y,flip))
                    measure+=Fraction(a,p)
        def shifted(l,k):
            return max(0,(l+k)//p-K)

        shifts=[]
        for k in range(p):
            total=0
            for v,y,flip in small:
                total+=shifted(info[v][flip],k)-shifted(info[y][flip],k)
            shifts.append(total)
        assert sum(shifts)<=sum(info[v][o]-info[y][o] for v,y,o in small)
        stats["shift_trials"]+=p
        offset=0
        intervals=defaultdict(list)
        for v,flip in origins:
            raw=max(0,info[v][flip]-K*p)
            intervals[flip].append((raw,raw))
        for v,y,flip in small:
            intervals[flip].append((max(0,info[y][flip]-K*p),info[v][flip]-K*p))
        total_budget=Fraction(0)
        for o in range(2):
            stack=[[0,0]]
            for left,right in sorted(intervals[o]):
                if left>stack[-1][1]:
                    stack.append([left,right])
                else:
                    stack[-1][1]=max(stack[-1][1],right)
            assert all(any(a<=max(0,z[o]-K*p)<=b for a,b in stack) for z in info)
            assert all(any(y==o and a<=info[x][o]-K*p<=b for x,y in origins) for a,b in stack[1:])
            total_budget+=sum((Fraction(b-a,p)+(2 if a else 0)) for a,b in stack)
            stats["real_components"]+=len(stack)
        z=[[shifted(a,offset),shifted(b,offset)] for a,b in info]
        built=Unary()
        for v,op in enumerate(g.op):
            for o in range(2):
                val=z[v][o]
                if not val:
                    continue
                if op[0]=="p":
                    # In the run-length graph we check the distinct count only.
                    continue
                x,y=op[1:] if not o else op[1:][::-1]
                a=len(g.raw[x])
                if info[v][o]<=a:
                    assert val==z[x][o]
                elif a<3*p:
                    assert 0<=val-z[y][o]<=3
                    if ordinary:
                        built.put(val,z[y][o])
                else:
                    parts=[z[x][o]]
                    if info[v][o]>=a+p:
                        parts.append(z[y][o])
                    assert 0<=val-sum(parts)<=K+1
                    if ordinary:
                        built.put(val,*parts)
        positive={x for pair in z for x in pair if x}
        assert len(positive)<=total_budget
        assert total_budget<=2*len(origins)+Fraction(sum(info[v][o]-info[y][o] for v,y,o in small),p)
        other={shifted(x,shifts.index(min(shifts))) for pair in info for x in pair}
        assert len(other-{0})<=len(origins)+min(shifts)
        if ordinary:
            assert positive<=built.values.keys()

        required=set()
        for full in sorted(flanked):
            v=next(v for v,x in enumerate(g.raw) if full in x)
            op=g.op[v]
            assert op[0]=="c"
            start=g.raw[v].find(full)+1
            L=len(full)-2
            a,b=op[1:]
            x=len(g.raw[a])-start
            y=L-x
            assert min(x,y)>=0
            if x>=p:
                assert info[a][1]==x
            if y>=p:
                assert info[b][0]==y
            if min(x,y)>=3*p:
                assert v not in both
                both.add(v)
                stats["two_long_parts"]+=1
                parts=(z[a][1],z[b][0])
            else:
                parts=(z[a][1] if x>y else z[b][0],)
                if (v,x>=y) in longside:
                    stats["repeated_short_side"]+=1
                longside.add((v,x>=y))
                stats["short_side"]+=1
            for target in range(L//p-slack,L//p+1):
                assert 0<=target-sum(parts)<=2*K+2
                required.add(target)
                if ordinary:
                    built.put(target,*parts)
        if ordinary:
            cost+=built.check(required)
        number+=len(required)
        stats["required_lengths"]+=len(required)
        stats["distinct_z"]+=len(positive)
        stats["flanked_words"]+=len(flanked)
    assert measure<=12*len(g.op)
    assert number <= (2*K+4)*(len(both)+len(heavy)+measure)
    assert cost<= (2*K+5)**2 * 20*len(g.op)
    stats["small_changes_upper_bound_sum"]+=int(measure)
    stats["unary_rhs_symbols"]+=cost
    stats["classes"]+=len(classes)
    stats["graphs"]+=1
    stats["includes_power_rules"]+=int(not ordinary)


def cases():
    rng=Random(91874)
    for p in range(1,5):
        for atom in product(range(2),repeat=p):
            if not canonical(bytes(atom)):
                continue
            for n in (16,21):
                t=bytes(atom)*n+bytes(atom[:p-1])
                for skew in (-1,0,1):
                    g=Graph()
                    audit(g,g.spelling(t,skew))
    for _ in range(120):
        g=Graph()
        v=g.letter(3)
        for j in range(rng.randrange(2,9)):
            word=bytes(rng.randrange(3) for _ in range(rng.randrange(1,8)))
            e=rng.randrange(14,60)
            y=g.rep(g.spelling(word),e) if rng.getrandbits(1) else g.spelling(word*e,rng=rng)
            v=g.cat(v,y)
            if rng.getrandbits(1):
                v=g.cat(v,g.letter(3))
        audit(g,v)
    # Both flanks lie in the graph. Place the split both near and far from the ends.
    for q in range(1,8):
        for r in range(q):
            motif=bytes([1])*(q-1)+bytes([0])
            for left in (0,1,2,3,9):
                for power in (True,False):
                    g=Graph()
                    def make(k):
                        return g.rep(g.spelling(motif),k) if power else g.spelling(motif*k)
                    a=g.letter(4)
                    if left:
                        a=g.cat(a,make(left))
                    b=make(27-left)
                    if r:
                        b=g.cat(b,g.spelling(motif[:r]))
                    b=g.cat(b,g.letter(5))
                    audit(g,g.cat(a,b))
    # A power rule may have both a partial crossing of a short period and
    # an independent full extension of the period of its base.
    for z in (1,2):
        g=Graph()
        w=bytes([0])*3+bytes([1])
        a=g.spelling(w*19+w[:z])
        audit(g,g.rep(a,18))
    # A short interval repeated around many identical seams of a power.
    for k in (17,27):
        g=Graph()
        a=g.spelling(bytes([0])*k+bytes([1])+bytes([0])*k)
        audit(g,g.rep(a,k))
    for x in (bytes([0]),bytes([1,0,0]),bytes([0,0,1,2,1])):
        for k in (1024,1467):
            for compressed in (False,True):
                g=Graph()
                piece=g.rep(g.spelling(x),k) if compressed else g.spelling(x*k)
                root=g.cat(piece,g.cat(g.letter(9),g.cat(g.spelling(x),piece)))
                audit(g,root,1024,256,218)
    for k in ("two_power_origins","real_components","two_long_parts","short_side","power_origins","heavy_origins","distinct_z"):
        assert stats[k]>0,k


if __name__=="__main__":
    cases()
    print(json.dumps(dict(sorted(stats.items())),indent=2))
