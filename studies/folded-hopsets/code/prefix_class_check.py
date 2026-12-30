"""Exhaust all 4 by 4 relations, then stress longer destination-prefix trees."""
from itertools import product
from collections import Counter,defaultdict
from random import Random
from math import log,ceil

def label(a,z,i):
    return (tuple(x+y for x,y in zip(a[:i],z[:i])),a[i:],a[i]+z[i])

def audit(A,Z,edges,d,Lnum,Lden,stats):
    n=max(len(A),len(Z))
    frontier=[(A,Z,edges)]
    discarded=0
    for i in range(d):
        nxt=[]
        for left,right,here in frontier:
            assert len({z[:i] for z in right})==1
            used={}
            freq=Counter()
            for a,z in here:
                mark=label(a,z,i)
                key=(a,z[i])
                assert used.setdefault(mark,key)==key
                freq[key]+=1
            assert len(freq)==len(used)
            threshold=(len(right)+len(left)-1)//len(left)
            for t in range(1,len(right)+1):
                rich=sum(k>=t for k in freq.values())
                assert rich*Lden*t<=2*Lnum*(t*len(left)+len(right))
            rich={key for key,v in freq.items() if v>=threshold}
            drop=sum(f for f in freq.values() if f<threshold)
            assert drop*Lden<=2*Lnum*len(right)*(2+log(n))
            assert len(rich)*Lden<=4*Lnum*len(left)
            discarded+=drop
            stats['class_checks']+=1
            stats['discarded']+=drop
            children=defaultdict(list)
            for a,z in here:
                if (a,z[i]) in rich:children[z[i]].append((a,z))
            for j,child in children.items():
                aset={a for a,z in child}
                zset={z for z in right if z[i]==j}
                assert len(aset)==sum(jj==j for a,jj in rich)
                nxt.append((aset,zset,child))
        frontier=nxt
    kept=sum(len(part) for _,_,part in frontier)
    assert kept+discarded==len(edges)
    assert all(len(Z)==1 and len(h)<=len(A) for A,Z,h in frontier)
    assert kept*Lden**d<=(4*Lnum)**d*len(A)
    stats['relations']+=1
    stats['kept']+=kept

def exhaustive(stats):
    d=2
    pts=list(product(range(2),repeat=d))
    allpairs=list(product(pts,repeat=2))
    m=len(pts)
    tables=[]
    for i in range(d):
        mp={}
        tables.append([1<<mp.setdefault(label(a,z,i),len(mp)) for a,z in allpairs])
    N=1<<(m*m)
    cache=[0]*N
    top=[0]*N
    left=[0]*N
    right=[0]*N
    marks=[[0]*N for _ in range(d)]
    for M in range(1,N):
        bit=M&-M
        b=bit.bit_length()-1
        x=M^bit
        left[M]=left[x]|1<<(b//m)
        right[M]=right[x]|1<<(b%m)
        for T,H in zip(tables,marks):H[M]=H[x]|T[b]
        count=max(H[M].bit_count() for H in marks)
        den=left[M].bit_count()+right[M].bit_count()
        assert 840%den==0
        top[M]=cache[M]=count*(840//den)
    # Maximum number of marks per incident vertex for every subrelation.
    for i in range(m*m):
        for mask in range(N):
            if mask>>i&1:cache[mask]=max(cache[mask],cache[mask^(1<<i)])
    for mask in range(N):
        edges=[e for i,e in enumerate(allpairs) if mask>>i&1]
        audit(pts,pts,edges,d,cache[mask],840,stats)
        if top[mask]<cache[mask]:stats['proper_subset_stronger']+=1
    assert stats['proper_subset_stronger']>0

def larger(stats):
    rng=Random(31579)
    for d,B in [(3,3),(5,2),(3,5),(4,3)]:
        pts=list(product(range(B),repeat=d))
        # An upper bound for the mark density of every subrelation is the alphabet.
        for j in range(35):
            A=rng.sample(pts,1+rng.randrange(len(pts)))
            selected=rng.sample(pts,1+rng.randrange(len(pts)))
            threshold=rng.randrange(1,20)
            edges=[(a,z) for a,z in product(A,selected) if rng.randrange(20)<threshold]
            audit(A,selected,edges,d,B,1,stats)

def negative():
    # Overwriting with the final coordinate destroys the ability to recover a.
    a=(0,0)
    b=(1,0)
    z=(0,1)
    overwrite=lambda a,z,i:(z[:i],a[i:],z[i])
    assert overwrite(a,z,1)==overwrite(b,z,1)
    assert label(a,z,1)!=label(b,z,1)
    c=(1,1)
    assert label(a,c,1)==label(b,z,1)
    print('controls verified: overwrite loses origin, missing prefix allows collision')

if __name__=='__main__':
    st=Counter()
    exhaustive(st)
    print('exhaustive',sorted(st.items()))
    st.clear()
    larger(st)
    assert st['discarded']>0
    print('larger',sorted(st.items()))
    negative()
