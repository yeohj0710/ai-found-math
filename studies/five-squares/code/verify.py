"""Exact verification of the five-square side-product bound. Python 3.10+."""
from itertools import combinations, permutations, product
from math import isqrt, prod
from collections import Counter
from pathlib import Path
import json, gzip

N = range(5)
PAIRS = list(combinations(N, 2))
TRIPLES = list(combinations(N, 3))
S, W, R, X, Y = [range(i, i+5) for i in range(0,25,5)]
# Row format (upper bound, (variable, coefficient), ...). Repeated indices add.
def symmetries(p):
    for a in (p, tuple(p.index(i) for i in N)):
        for b in (a, a[::-1]):
            yield b
            yield tuple(4-i for i in b)

def representatives():
    return [p for p in permutations(N) if p == min(symmetries(p))]

def axes(p,i,j):
    return (X,Y) if p[i] < p[j] else (Y,X)

def initial(p):
    for i in N:
        for A in (X,Y):
            yield (0,(W[i],1),(A[i],-1))
            yield (2,(W[i],1),(A[i],1))
        yield (0,(S[i],1),(W[i],-1))
        yield (0,(R[i],1),(S[i],-1))
        yield (0,(S[i],3415),(W[i],-2415),(R[i],-1000))
    for i,j in PAIRS:
        yield (1,(S[i],1),(S[j],1))
        A,B = axes(p,i,j)
        for sign in (-1,1):
            yield (0,(A[i],1),(A[j],-1),(B[i],sign),(B[j],-sign))
        for a,b in product((10,8,7),repeat=2):
            yield (0,(S[i],20*a),(W[i],-a*a),(S[j],20*b),(W[j],-b*b),
                   (A[i],100),(A[j],-100))
    for I in TRIPLES:
        yield (-1,*[(S[i],-1) for i in I])
    yield amgm([1]*5,1959,1000)

def amgm(d,b,k):
    assert len(d)==5 and min(d)>0 and b>0 and k>0
    assert 108*b**5 <= (5*k)**5*prod(d)
    return (-b,*[(S[i],-k*d[i]) for i in N])

def chord(idx):
    A = (X,Y)[idx%2]
    for i,j in permutations(TRIPLES[idx//2],2):
        yield (0,(S[i],2415),(W[i],-1415),(S[j],2415),(W[j],-1415),
               (A[i],-1000),(A[j],1000))

# A state is (transverse sign, lower numerator, upper numerator, denominator).
def children(state):
    sign,L,U,D = state
    if sign:
        return [(sign,2*L,L+U,2*D),(sign,L+U,2*U,2*D)]
    return [(d,l,u,4) for d in (1,-1) for l,u in ((0,1),(1,2),(2,4))]

def interval(p,k,state):
    i,j = PAIRS[k]
    A,B = axes(p,i,j)
    sign,L,U,D = state
    yield (0,(B[i],sign),(B[j],-sign))
    # Unnormalized, test the left side at U/D.
    def low(m):
        return [((W[m],10000*D),(R[m],-10000*U)),
                ((R[m],10000*D),(W[m],10000*L)),
                ((S[m],isqrt(10**8*(D*D+L*L))),),
                ((S[m],20000*(D+L)),(W[m],-10000*(D+L))),
                ((S[m],16000*(D+L)),(W[m],-6400*(D+L)))]
    for a,b in product(low(i),low(j)):
        yield (0,*a,*b,(A[i],10000*D),(A[j],-10000*D),
               (B[i],sign*10000*U),(B[j],-sign*10000*U))
    # Divide by 1+t, test the left side at L/D, then multiply by 1+L/D.
    def norm(m):
        return [((W[m],D*(D+L)*10000),(R[m],-U*(D+L)*10000)),
                ((R[m],D*(D+U)*10000),(W[m],L*(D+U)*10000)),
                ((S[m],isqrt(10**8*(D*D+U*U))*(D+L)),)]
    for a,b in product(norm(i),norm(j)):
        yield (0,*a,*b,(A[i],10000*D*(D+U)),(A[j],-10000*D*(D+U)),
               (B[i],sign*10000*L*(D+U)),(B[j],-sign*10000*L*(D+U)))

def contradiction(rows,weights):
    assert weights and len(weights)%2 == 0
    c = [0]*25
    cost = 0
    for j,v in zip(weights[::2],weights[1::2]):
        assert type(j) is int and 0<=j<len(rows) and type(v) is int and v>0
        b,*terms = rows[j]
        cost += b*v
        for i,a in terms:
            c[i] += a*v
    # All variables are in [0,2]. Strict contradiction is required.
    return cost < 2*sum(min(a,0) for a in c)

ROOT = (0,0,1,1)
def verify(trees):
    assert __debug__
    counts = Counter()
    reps = representatives()
    assert len(reps)==len(trees)==23
    assert {q for p in reps for q in symmetries(p)} == set(permutations(N))
    for p,tree in zip(reps,trees):
        def visit(node,rows,states):
            tag,*args = node
            counts[tag]+=1
            if tag=='end':
                assert contradiction(rows,args)
            elif tag=='mean':
                d,b,child=args
                assert type(b) is int and all(type(v) is int for v in d)
                visit(child,rows+[amgm(d,b,10000)],states)
            elif tag=='line':
                idx,*branches=args
                assert 0<=idx<20 and len(branches)==6
                for row,child in zip(chord(idx),branches):
                    visit(child,rows+[row],states)
            else:
                assert tag=='axis'
                k,*branches=args
                assert 0<=k<10
                opts=children(states.get(k,ROOT))
                assert len(opts)==len(branches)
                for state,child in zip(opts,branches):
                    visit(child,rows+list(interval(p,k,state)),{**states,k:state})
        visit(tree,list(initial(p)),{})
    print("120 orders, 23 orbits.",dict(counts))
    return counts

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O.")
    with gzip.open(Path(__file__).with_name("five.json.gz"),"rt",encoding="ascii") as f:
        verify(json.load(f))
