"""Exact tests for three offers, including ties and sharpness."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import prod
from random import Random

def T(law,t):
    return sum(p*max(x,t) for x,p in law)

def orders(laws):
    for order in permutations(range(len(laws))):
        t=Q(0)
        for i in reversed(order):
            t=T(laws[i],t)
        yield t

def offline(laws):
    return sum(max(x for x,p in z)*prod(p for x,p in z) for z in product(*laws))

def check(cond):
    if not cond:
        raise ArithmeticError("Verification failed")

def envelope(points):
    # Slope increases of the lower convex hull.
    hull=[]
    for x,y in sorted(points):
        if hull and x==hull[-1][0]:
            continue
        while len(hull)>1:
            (a,b),(c,d)=hull[-2:]
            if (d-b)*(x-c)<(y-d)*(c-a):
                break
            hull.pop()
        hull.append((x,y))
    s=Q(0)
    law=[]
    for i,(x,y) in enumerate(hull):
        t=Q(1) if i+1==len(hull) else Q(hull[i+1][1]-y,hull[i+1][0]-x)
        check(s<=t<=1)
        if t>s: law.append((x,t-s))
        s=t
    check(all(T(law,t)<=h for t,h in points))
    return law

def subsets(laws):
    n=len(laws)
    value={0:Q(0)}
    for S in range(1,1<<n):
        value[S]=max(T(laws[i],value[S^(1<<i)]) for i in range(n) if S>>i&1)
    return value

def reduced(laws):
    n=len(laws)
    N=(1<<n)-1
    value=subsets(laws)
    V=value[N]
    check(V==max(orders(laws)))
    d=[min(value[S|1<<i]-value[S] for S in range(N+1) if not S>>i&1) for i in range(n)]
    r=V-sum(d)
    sums=[sum(d[i] for i in range(n) if S>>i&1) for S in range(N+1)]
    v=[value[S]-sums[S] if S.bit_count()<=n-2 else r for S in range(N+1)]
    check(all(0<=v[S]<=v[S|1<<i]<=r for i in range(n) for S in range(N+1)))
    new=[]
    for i in range(n):
        pts=[(sums[S]+v[S],sums[S]+v[S|1<<i]) for S in range(N+1) if not S>>i&1]
        law=envelope(pts)
        for x,p in list(laws[i])+law+pts:
            check(T(laws[i],x)<=d[i]+T(law,x))
        new.append(law)
    M=offline(laws)
    bound=sum(d)+offline(new)
    check(M<=bound)
    return V,M,d,r,v,new,bound

def three(laws):
    V,M,d,r,g,w,bound=reduced(laws)
    check(4*bound<=5*V)
    if r==0 or max(d)==0:return
    i,j,k=sorted(range(3),key=lambda i:d[i])
    x,y,z=d[i],d[j],d[k]
    u,v=r-g[1<<i],r-g[1<<j]
    def stairs(y,u,v):
        base=(y+u+z)/(r+y+z)
        return (min((y+u)/(r+y-v),base) if r+y>v else base,max(z/(z+v),base))
    A,B=stairs(y,u,v)
    H,K=stairs(x,v,u)
    def term(a,b,s,t):
        return [(0,a),(s,b-a),(t,1-b)]
    W0=term(A,B,r+y-v,V-x)
    W1=term(H,K,r+x-u,V-y)
    before=sum(d)+offline([W0,W1,w[k]])
    labels=offline([term(A,B,y,y+z),term(H,K,x,x+z)])
    G=r+x-3*(z+y)+4*(B*K*(z-y+x)+(B+A*K)*(y-x)+A*H*x)
    check(bound<=before<=V+labels and 0<=G==V-4*labels)

def main():
    h=Q(1,2)
    slack=[[(1,h),(3,h)],[(0,h),(2,h)],[(1,Q(1))]]
    print("unequal first decisions",list(orders(slack)))
    three(slack)
    wide=[(0,h),(2,h)]
    narrow=[(0,Q(1,3)),(Q(3,2),Q(2,3))]
    check(offline([wide,wide,narrow])==Q(7,4)>Q(13,8))
    check(offline([narrow]*3)==Q(13,9)<Q(13,8))
    for e in [Q(1,2),Q(1,20),Q(1,10000)]:
        laws=[[(0,h),(1,h)],[(h,1-e),(h+h/e,e)],[(0,Q(1))]]
        check(set(orders(laws))=={1} and offline(laws)==(5-e)/4)
        three(laws)
    pool=[[(i,h),(j,h)] for i,j in combinations_with_replacement(range(4),2)]
    count=0
    for laws in combinations_with_replacement(pool,3):
        three(laws)
        count+=1
    rng=Random(34189)
    def law():
        weights=[rng.randrange(1,9) for _ in range(rng.randrange(1,6))]
        return [(rng.randrange(12),Q(val,sum(weights))) for val in weights]
    for _ in range(160):
        three([law() for _ in range(3)])
    print("three offers passed",count,"multisets plus 160 random rational triples")

if __name__=='__main__': main()
