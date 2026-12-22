"""Certificate tests for the reconfiguration bound. Python 3.10+, no packages."""
from itertools import combinations,combinations_with_replacement
from fractions import Fraction as F
from math import isqrt
from collections import Counter

stats=Counter()
def check(ok):
    if not ok: raise ValueError("Invariant violated")

def ceil_alpha(a,b):
    # ceil((3+sqrt(5))*a/(2b)), a,b positive integers.
    return (3*a+isqrt(5*a*a))//(2*b)+1

def limit(k):
    return (3*k-isqrt(5*k*k)-1)//2

def family(A,k,m,relaxed):
    # Candidate witnesses for every demand. All supporting voters, before filtering.
    rows=[]
    for l in range(min(k,max(map(len,A))),0,-1):
        q=ceil_alpha(len(A)*l,k) if relaxed else (len(A)*l+k-1)//k
        if q>len(A):continue
        for choices in combinations(range(m),l):
            X=frozenset(choices)
            support=frozenset(i for i,B in enumerate(A) if X<=B)
            if len(support)>=q:rows.append((l,X,support,q))
    return rows

def violation(A,S,rows):
    for l,X,support,q in rows:
        bad={i for i in support if len(A[i]&S)<l}
        if len(bad)>=q:return l,X,bad
    return None

def direct(A,S,k,relaxed):
    for size in range(1,len(A)+1):
        for group in combinations(A,size):
            common=frozenset.intersection(*group)
            l=max(len(B&S) for B in group)+1
            if len(common)<l:continue
            if not relaxed:
                if size*k>=l*len(A):return False
            else:
                d=2*size*k-3*l*len(A)
                if d>=0 and d*d>=5*(l*len(A))**2:return False
    return True

def anchors(A,rows):
    T=set()
    active=set(range(len(A)))
    for l,X,support,q in rows:
        # Descending demands. A failed test cannot become true later.
        if len(support & active)>=q:
            T.update(X)
            active.difference_update(support)
    return T

def compress(A,k,W,rows,T,small):
    n=len(A)
    u=limit(k)
    h=k-u
    H=[F(0)]
    for j in range(1,k+1):H.append(H[-1]+F(1,j))
    cap=[len(B&W) for B in A]
    def score(S):
        return sum(H[min(l,len(B&S))] for l,B in zip(cap,A))
    full=set(W)
    route=[W]
    def bridge(required,protect):
        check(len(required|protect)<=k and protect<=full)
        for add in sorted(required-full):
            out=min(full-(required|protect))
            full.remove(out)
            full.add(add)
            route.append(frozenset(full))
            check(protect<=full and len(full)==k)
        check(required<=full)
    S=set(W)
    ceiling=score(S)
    adds=dels=0
    while len(S)>h:
        old=S.copy()
        P=score(S)
        loss,c=min((P-score(S-{x}),x) for x in S)
        check(loss<=F(n,h+1))
        S.remove(c)
        dels+=1
        number=0
        check(dels<=u*(h+1))
        while (bad:=violation(A,S,rows)):
            l,X,voters=bad
            d=min(X-S)
            gain=score(S|{d})-score(S)
            check(gain>F(n,h) and score(S|{d})<=ceiling)
            S.add(d)
            adds+=1
            number+=1
            check(adds*(h+1)<=dels*h and len(S)<k)
        stats['peak batch']=max(stats['peak batch'],number)
        stats['repairs']+=number
        bridge(S,old)
    check(adds<=h*u and len(S)==h)
    bridge(T,S)
    check(len(route)-1<=u*(h+1))
    for x in route:
        check(not violation(A,x,rows))
        if small:check(direct(A,x,k,True))
    return route

def experiment(A,k,m,starts=None):
    small=len(A)<=5
    exact=family(A,k,m,False)
    relaxed=family(A,k,m,True)
    T=anchors(A,relaxed)
    check(len(T)<=limit(k) and not violation(A,T,relaxed))
    if starts is None:
        starts=map(frozenset,combinations(range(m),k))
    previous=None
    for W in starts:
        valid=not violation(A,W,exact)
        if small:check(valid==direct(A,W,k,False))
        if not valid:continue
        route=compress(A,k,W,relaxed,T,small)
        stats['endpoint paths']+=1
        if previous is not None:
            join=list(previous)
            x=set(join[-1])
            y=route[-1]
            for a,b in zip(sorted(x-y),sorted(y-x)):
                x.remove(a)
                x.add(b)
                check(T<=x and not violation(A,x,relaxed))
                join.append(frozenset(x))
            join+=list(reversed(route[:-1]))
            u=limit(k)
            check(len(join)-1<=2*u*(k-u+1)+k)
            check(all(len(a^b)==2 for a,b in zip(join,join[1:])))
            stats['joined paths']+=1
        previous=route
    check(previous is not None)
    stats['instances']+=1

if __name__=='__main__':
    for k in range(1,10001):
        u=limit(k)
        h=k-u
        check(u*u-3*k*u+k*k>0 and (u+1)**2-3*k*(u+1)+k*k<0)
        check(h*h+h*k>k*k)
    m=4
    types=[frozenset(i for i in range(m) if x>>i&1) for x in range(1<<m)]
    for votes in combinations_with_replacement(types,3):
        for k in (1,2,3,4):
            experiment(votes,k,m)
    for k in range(16,25):
        A=[frozenset({i//2,k+i%2}) if i<12 else frozenset({i//2}) for i in range(2*k)]
        W=frozenset(range(k))
        Z=W-{0,1}|{k,k+1}
        experiment(A,k,k+2,[W,Z])
    check(stats['peak batch']>=2)
    print(dict(stats))

