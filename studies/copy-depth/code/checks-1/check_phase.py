"""Independent arithmetic and direct matching checks for the phase line lower bound."""
from math import isqrt
from collections import Counter
from balance import validate,compress

def floor_a(x):
    return (isqrt(5*x*x)-x)//2

def phase_word(m):
    return tuple(floor_a(i+1)-floor_a(i) for i in range(m))

def ranks(m):
    # Use integer comparisons via a sufficiently fine grid and also check adjacent pairs.
    c=32*m
    keys=[floor_a(c*x)-c*floor_a(x) for x in range(m)]
    assert len(set(keys))==m
    order=sorted(range(m),key=keys.__getitem__)
    out=[0]*m
    for r,x in enumerate(order): out[x]=r
    return out,order

def encode(value,L,sigma):
    a=[1,1,1,1,0,1,1,0]
    for i in range(L):
        a.extend((0,value%sigma,0,i.bit_count()%2))
        value//=sigma
    assert value==0
    return a+[0,0,0]

def coded(k,sigma,m,extra=0):
    L=1
    while sigma**L<2*k: L+=1
    q=11+4*L
    w=[]
    tags=[]
    for j in range(k):
        t=m+int(j<extra)
        rank,ordr=ranks(t)
        a=phase_word(t)
        for i,b in enumerate(a):
            w.extend(encode(2*j+b,L,sigma))
            tags.extend((j,r,rank[i]) for r in range(q))
    return w,tags,q

def all_translations(w,tags,q,M,stats):
    n=len(w)
    # A maximal common segment for each nonzero shift dominates every subsegment.
    for delta in range(1,n):
        i=0
        while i+delta<n:
            if w[i]!=w[i+delta]:
                i+=1
                continue
            j=i
            cost=0
            while i+delta<n and w[i]==w[i+delta]:
                a,b=tags[i],tags[i+delta]
                cost+=abs(a[2]-b[2]) if a[:2]==b[:2] else M
                i+=1
            span=i-j
            assert span<2*q or delta%q==0
            assert cost<=64*q*M
            assert span<=256*delta
            stats['maximal_diagonals']+=1
            stats['matched_subintervals']+=span*(span+1)//2
            stats['full_code_matches']+=span>=2*q
            stats['max_scaled_cost_milli']=max(stats['max_scaled_cost_milli'],1000*cost//(q*M))
    # Any long reversed occurrence would imply a reversed complete code.
    seen={tuple(w[i:i+q]) for i in range(0,n-q+1,q)}
    for i in range(n-q+1):
        assert tuple(reversed(w[i:i+q])) not in seen
        stats['reverse_windows']+=1

def verify(m,stats):
    a=phase_word(m)
    rank,ordr=ranks(m)
    s=[ordr[(rank[i]+1)%m] for i in range(m)]
    assert len(compress(s))<=3
    roots={i for i in range(m) if a[i]!=a[s[i]]}
    assert len(roots)==2
    dst=[None if i in roots else v for i,v in enumerate(s)]
    depth=validate(a,dst)
    assert len(compress(dst))<=5
    for d in range(1,m):
        l=0
        for i in range(m-d-1,-1,-1):
            l=l+1 if a[i]==a[i+d] else 0
            if l:
                assert l*abs(rank[i]-rank[i+d])<=32*m
                assert l<=96*d
                stats['raw_pairs']+=1
    stats['rotation_lengths']+=1

if __name__=='__main__':
    stats=Counter()
    for m in range(2,201): verify(m,stats)
    for k,m,sigma in [(1,65,2),(2,31,2),(3,22,3),(5,16,2),(10,7,4),(16,6,35),(6,12,5)]:
        w,t,q=coded(k,sigma,m,k//2)
        all_translations(w,t,q,m+1,stats)
        stats['coded_texts']+=1
    print(dict(stats))
