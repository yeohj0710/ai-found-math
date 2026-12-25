# exact check of the Corollary 8 rounding inequalities (parts 1 and 2), plus Theorem 2 / Lemma 3 constants
from fractions import Fraction as F
import random, math
rng=random.Random(3)
def p2(x,up=False):
    k=0; y=F(1)
    while y>x: y/=2
    while 2*y<=x: y*=2
    return y if (y==x or not up) else 2*y
for tr in range(4000):
    n=rng.randint(1,8); m=rng.randint(1,12); xi=F(1,rng.choice([1,2,3,8,50]))
    E=[(rng.randrange(n),rng.randrange(n),F(rng.randint(0,30),rng.randint(1,30))*F(2)**rng.randint(-12,12)) for _ in range(m)]
    td=[F(0)]*n
    for u,v,c in E: td[u]+=c; td[v]+=c
    mode=rng.random()<.5
    if mode: w=[d+(F(rng.randint(0,9),7)*F(2)**rng.randint(-9,9) if rng.random()<.5 else 0) for d in td]; bud=xi
    else:
        w=[F(0)]*n
        for u,v,c in E:
            if c: r=p2(c,True); w[u]+=r; w[v]+=r
        bud=xi/2
    W=sum(w)
    if W==0: continue
    W0=sum(p2(x) for x in w if x>0); assert W/2<W0<=W
    z=bud*W0/(8*(m+n)); d=[0]*n; cp=[]
    for u,v,c in E: k=c//z; cp.append(k); d[u]+=k; d[v]+=k
    mp=sum(cp)
    for v in range(n):
        if w[v]==0: assert d[v]==0; continue
        assert d[v]<=w[v]/z
        while d[v]<w[v]/z: d[v]+=2; mp+=1
        assert w[v]<=z*d[v]<w[v]+2*z
    assert W/2<=z*mp<=W/2+n*z and mp>=m+n and mp<=8*(m+n)/bud+n
    # worst case crossing: theorem allows (bud/4)*mp crossing copies
    assert (bud/4)*z*mp+m*z<=bud*W/2
    if not mode: assert bud*W/2<=xi*sum(td)/2 and all(a<=b<=2*a for a,b in zip(td,w))
print("cor8 ok")
for l in range(2,400):
    Q=2**math.ceil(math.log2(2**14*l**3)); g=1+l+8*math.ceil(math.log2(l)); assert g<=1+9*l
    assert F(1+(1+9*l)*2**l)*F(256*l**3,Q)**l<1
    assert (1-1/(4*l))**l>=.5 and (1+1/(4*l))**l<=2
    h=math.ceil(math.log2(l)); assert 129**h<=2**(8*h)
print("lemma3 constants ok")
