"""Integer checker, Python 3.10 or newer. Run without -O. No solver needed."""
from math import gcd,isqrt
from functools import cache
from collections import Counter
from pathlib import Path
import sys
if not __debug__:raise SystemExit('Assertions must be enabled.')
root=Path(__file__).resolve().parent
def lines(file):
    with (root/file).open(encoding='ascii')as f:
        for s in f:
            if s.strip():yield s.split()
def prime(k):
    return k>=2 and all(k%d for d in range(2,isqrt(k)+1))
small=tuple(q for q in range(2,161) if prime(q))
@cache
def primes_in(j):
    return [q for q in small if j%q==0]
rays=[tuple(map(int,line))for line in lines('rays.txt')]
base=(*range(1,27),28,29,30,34,36,38,40,42,44,46,48)
assert rays[0]==(96,2,0,8,0,*base)
def validate(row):
    K,s,z,m,mask,*J=row
    assert 2<=K<=160 and 1<=s<=K and s<=m<=K and m%2==0
    assert z in (0,1)and mask in (0,2,4,6)
    assert J and len(J)==len(set(J))and 1<=min(J)<=max(J)<=K//2
def premise(row,C):
    K,s,z,m,mask,*J=row
    def B(i):return 512+i
    def G(q,r):return 2048+q*q+r
    if len(C)==1:
        v,=C
        return (v==B(m) or z and 1<=-v-512<s or
                any(v==-G(3,r) and (mask>>r)&1 for r in (1,2)))
    if all(a<0 for a in C):
        if len(C)==2:
            q=next((q for q in small if all(G(q,0)<-a<G(q,q) for a in C)),None)
            return q is not None
        return (len(C)==3 and any(C=={-v,-(2*j),-B(2*j)} for j in J for v in (j,B(j))))
    if any(a<1 for a in C):return False
    j=min(C)
    if not 1<=j<=K:return False
    if C=={j,2*j}and 2*j<=K:return True
    if s<=j and C=={j,B(j),B(2*j)}:return True
    for a in C:
        i=a-512
        if not(s<=i and 2*i+j<=2*K):continue
        want={j,B(i),B(i+j)}
        if i>j:want.add(B(i-j))
        want.update(G(q,i%q)for q in primes_in(j) if i%q)
        if C==want:return True
    return False
def replay(row,stream,stat):
    clauses=[None]
    for line in stream:
        if line==['end']:
            assert clauses[-1]==set()
            return
        a=list(map(int,line))
        if 0 not in a:
            C=set(a)
            assert len(C)==len(a)and premise(row,C), (row,C)
            stat['premises']+=1
        else:
            sep=a.index(0)
            C=set(a[:sep])
            assert len(C)==sep and all(-q not in C for q in C)
            # Everything in false is false in the putative counterassignment.
            false=set(C)
            for i in a[sep+1:]:
                assert 1<=i<len(clauses)
                rem=clauses[i]-false
                if not rem:break
                assert len(rem)==1
                x,=rem
                assert -x not in false
                false.add(-x)
            else:raise AssertionError('No conflict')
            stat['derived']+=1
        clauses.append(C)
    raise AssertionError('truncated RUP')
def all_rays():
    st=Counter()
    stream=lines('rays.rup')
    for i,row in enumerate(rays):
        validate(row)
        assert next(stream)==['row',str(i)]
        replay(row,stream,st)
    assert next(stream,None)is None
    print('Implications',len(rays),dict(st))
def cap(c,known,t):
    # The paths are counted from the high end. Each step consumes a pair or singleton.
    remaining={d for d in range(2,c,2)if d not in known}
    entries=-1
    while remaining:
        d=max(remaining)
        remaining.remove(d)
        if d%4==0:remaining.discard(d//2)
        entries+=1
    if t<=4 and c<=169:
        entries=min(entries,c//(6 if c<=67 else 5 if c<=113 else 4))
    return entries
def charge(rowid,x,p,n,b,t,known):
    assert 1<=x and gcd(p,x)==1
    c=p-2*n
    if rowid==-1:
        assert {4*x,8*x}<=known
        assert 8*x<p
        return p-8*x,[4*x]
    assert 0<=rowid<len(rays)
    K,s,z,m,g,*J=rays[rowid]
    assert c<=s*x and K*x<=n-c
    if z:assert (s-1)*x<p-2*b-t
    for r in [1,2]:
        if g>>r&1:assert (p-r*x)%3
    return p-m*x,[j*x for j in J]
def introw(stream,tag):
    a=next(stream)
    assert a[0]==tag
    return list(map(int,a[1:]))
def certs(den=5000):
    st=Counter()
    stream=lines('weights.txt')
    blocks={}
    least=None
    for head in stream:
        assert head[0]=='bound'
        n,b,e,*upper=map(int,head[1:])
        t=b//den
        assert n>=5000 and n<=b and 2<=e<=n//4 and e%2==0
        C=introw(stream,'offsets')
        assert len(upper)==len(C) and C==sorted(set(C))and C
        assert 31<=C[0]-2*(b-n)and 8*C[-1]<=n
        assert 2*b+t<2*n+C[0] and all(prime(2*n+c) for c in C)
        known,first=blocks.setdefault((n,b),(set(),C[0]))
        assert e not in known and first<=C[0]
        for c,k in zip(C,upper):
            assert 0<=cap(c,known,t)<=k,(n,e,c,cap(c,known,t),k)
        demand=Counter()
        T=introw(stream,'prices')
        assert T and len(T)%2==0
        total=0
        for u,a in zip(T[::2],T[1::2]):
            assert a>0 and 3*b<2*u<=4*n and gcd(e,u)==1
            st['centers']+=1
            total+=a
            for v in [u-e,u,u+e]:
                if v<=2*b+t:demand[v]+=a
        loads=[Counter() for c in C]
        R=introw(stream,'rules')
        assert R and len(R)%4==0
        for i,r,x,a in zip(R[::4],R[1::4],R[2::4],R[3::4]):
            assert a>0 and 0<=i<len(C)
            v,Y=charge(r,x,2*n+C[i],n,b,t,known)
            st['direct' if r==-1 else 'ray']+=1
            demand[v]-=a
            for y in Y:loads[i][y]+=a
        assert max(demand.values())<=0
        limit=sum(k*max(L.values(),default=0)for k,L in zip(upper,loads))
        assert total>limit
        if least is None or total-limit<least[0]:least=(total-limit,n,e,total,limit)
        known.add(e)
        st['certificates']+=1
        assert next(stream)==['end']
    for (n,b),(known,c) in blocks.items():
        assert all(v in known for v in range(2,c,2)),(n,c)
        print(n,b,c,len(known))
    print('Weights',dict(st),'least slack, n, e, total, limit',least)
    return sorted(blocks)
if __name__=='__main__':
    if 'weights' not in sys.argv:all_rays()
    if 'rays' not in sys.argv:certs()
