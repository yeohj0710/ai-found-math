"""Exhaust depth assignments on short lines. Compare two exact distance counts."""
from collections import Counter
from itertools import product
from math import log,log1p,isclose
from random import Random

def f(a):
    if not a: return 0.
    return log1p(a)+a*log1p(1/a)+min(a,1)*log(2)

def line(d):
    # Paid distance to a strictly earlier revelation (two exterior points free).
    n=len(d)
    cost=[min([i+1,n-i]+[abs(i-j) for j in range(n) if d[j]<d[i]]) for i in range(n)]
    prob_sum=weight=first=0
    entropy=0.
    gaps=[(0,n)]
    for t in range(1,max(d)+1):
        ng=[]
        for l,u in gaps:
            j=l
            sizes=[]
            bill=0
            for i in range(l,u):
                if d[i]!=t: continue
                if i>j:
                    ng.append((j,i))
                    sizes.append(i-j)
                sizes.append(1)
                j=i+1
                bill+=min(i-l+1,u-i)
            if j<u:
                sizes.append(u-j)
                ng.append((j,u))
            L=u-l
            assert sum(sizes)==L
            med=0
            while 2*sum(sizes[:med+1])<L: med+=1
            paid=sum(abs(a-med)*s for a,s in enumerate(sizes))
            assert paid==sum(min(sum(sizes[:b]),sum(sizes[b:])) for b in range(1,len(sizes)))
            assert paid<=2*bill
            local=sum(s*log(L/s) for s in sizes)
            assert local<=L*f(paid/L)+1e-8
            entropy+=local
            prob_sum+=L
            weight+=bill
            if t==1: first+=bill
        gaps=ng
    assert not gaps and prob_sum==sum(d) and weight==sum(cost)
    assert first==sum(c for c,t in zip(cost,d) if t==1)
    assert isclose(entropy,n*log(n),abs_tol=1e-7)
    h=prob_sum/n-1
    assert log(n)<=f(2*first/n)+(h*f(2*(weight-first)/(n*h)) if h else 0)+1e-8
    assert log(n)<=(h+1)*f(2*weight/(n*(h+1)))+1e-8
    return weight

if __name__=='__main__':
    cnt=Counter()
    rng=Random(52037)
    for n in range(1,9):
        for d in product(range(1,5),repeat=n):
            line(d)
            cnt['exhausted']+=1
    for n in (17,33,64,123):
        for h in (2,6,20,90):
            for _ in range(10):
                line([rng.randint(1,h) for i in range(n)])
                cnt['sparse']+=1
    print(dict(cnt))
