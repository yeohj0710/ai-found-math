"""Exact certificates for squares, standard Python 3.10+. No external input.
Reference: https://erich-friedman.github.io/mathmagic/1219.html
See proof.md for the reduction from continuous geometry to these checks.
"""
from fractions import Fraction as Q
from itertools import permutations,combinations
from functools import lru_cache
from math import prod

def require(condition):
    if not condition: raise ValueError("certificate failed")

def packing(boxes):
    for x,y,s in boxes:
        require(s>0 and 0<=x<=1-s and 0<=y<=1-s)
    for (x,y,s),(a,b,t) in combinations(boxes,2):
        require(x+s<=a or a+t<=x or y+s<=b or b+t<=y)
    return prod(s for x,y,s in boxes)

def seven():
    return [(Q(x,7),Q(y,7),Q(s,7)) for x,y,s in
            [(0,0,3),(3,0,3),(0,3,3),(3,3,2),(3,5,2),(5,3,2),(5,5,2)]]

def monotone(t):
    return all(a<b for a,b in zip(t,t[1:])) or all(a>b for a,b in zip(t,t[1:]))

def check7():
    target=packing(seven())
    require(target==Q(432,7**7)>Q(1,2048))
    long=short=0
    for p in permutations(range(7)):
        if any(monotone(t) for t in combinations(p,4)):
            # This quadruple sums to at most 1. Each remaining pair sums to at most 1.
            require(Q(1,4)**4 * Q(1,2)**3 < target)
            long+=1
            continue
        triples=[set(t) for t in combinations(p,3) if monotone(t)]
        # Two disjoint triples and two more meeting precisely at the omitted point.
        for a,b in combinations(triples,2):
            if a & b: continue
            r=set(p)-a-b
            witness=next(((c,d) for c,d in combinations(triples,2) if c&d==r),None)
            if witness:break
        else: raise ValueError(p)
        rows=[a,a,b,b,*witness]
        w=sorted(sum(i in t for t in rows) for i in p)
        require(w==[2,2,2,3,3,3,3] and Q(6,7)**7/prod(w)==target)
        short+=1
    require((long,short)==(4158,882))
    print("PASS 7, axis-parallel optimum",target,"permutations",long,short)

@lru_cache(None)
def trees(n):
    # Tuple of unordered children, sorted by (leaf count, subtree index).
    # Adjacent equal cut directions are flattened. Root direction is fixed.
    if n==1:return ((),)
    def rest(m,least):
        if m==0:
            yield ()
            return
        for k in range(least[0],min(n-1,m)+1):
            for i,t in enumerate(trees(k)):
                if (k,i)<least:continue
                for suffix in rest(m-k,(k,i)):
                    yield (t,)+suffix
    return tuple(rest(n,(1,0)))

@lru_cache(None)
def weights(t,x,y):
    # Parent cost xW+yH. Children stand side by side, W=sum W_i, H>=max H_i.
    # Split the y coefficient, repeat x, then exchange axes at each child.
    if not t:return x+y
    if len(t)==1:return weights(t[0],y,x)
    return max(weights(t[0],i,x)*weights(t[1:],x,y-i) for i in range(y+1))

def optimum_bound(t,budget):
    return max(weights(t,i,budget-i) for i in range(budget+1))

def scalars(x):
    return x,(1-x)/3,(1+2*x)/6,(5-8*x)/6

def twelve(x):
    x,b,e,d=scalars(x)
    return ([(i*x,0,x) for i in range(3)]
        +[(i*b,x+j*b,b) for i in range(2) for j in range(3)]
        +[(2*b+i*e,x,e) for i in range(2)]+[(2*b,x+e,d)])

def cubic(x):return 64*x**3-42*x**2-9*x+5

def check12():
    lo=Q(31487362238679,10**14)
    hi=Q(31487362238680,10**14)
    require(Q(1,4)<lo<hi<Q(1,3) and cubic(lo)>0>cubic(hi))
    target=packing(twelve(hi))
    require(target>Q(9,2**26))
    # Monotone factors bound the value at the irrational optimum from above.
    U=hi**3*scalars(lo)[1]**6*scalars(hi)[2]**2*scalars(lo)[3]
    require(Q(1351203919214,10**19)<target<U<Q(1351203919215,10**19))
    left=trees(12)
    require(len(left)==len(set(left))==21965)
    counts=[]
    for B in (4,8,12,18,36):
        # Weighted AM-GM. A tree not surviving this test is bounded by target.
        left=[t for t in left if optimum_bound(t,B)*target < Q(B,12)**12]
        counts.append(len(left))
    print('Remaining slicing shapes',counts)
    require(counts==[133,60,28,5,3])
    s=()
    u=(s,s);v=(s,s,s);p=(s,u)
    require(set(left)=={(v,(v,v,p)),(v,(p,(u,u,u))),(v,(p,(u,(u,u))))})
    # Check the stationarity identity as a polynomial at four rational points.
    # 9/x - 6/b + 2/e - 4/d has numerator cubic(x)/12 after multiplying by x*b*e*d.
    for z in (Q(1,5),Q(1,4),Q(1,3),Q(2,5)):
        x,b,e,d=scalars(z)
        require((9/x-6/b+2/e-4/d)*x*b*e*d==cubic(x)/12)
    print("PASS 12, slicing optimum between 1.351203919214e-7 and 1.351203919215e-7")
    print("Feasible rational product",float(target),"ratio to 9/2^26",float(target/Q(9,2**26)))

if __name__=='__main__':
    check7()
    check12()
