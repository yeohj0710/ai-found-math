"""Exact inequalities after constructing rational test distributions.

The smaller test constants K=4 and D=2d expose overlap on short inputs.
The proof uses exact optima with bound 1. This finite check only needs 9/8.
"""
from collections import Counter,defaultdict
from fractions import Fraction as F
from random import Random


def fractional_marks(t):
    n = len(t)
    blocks = defaultdict(set)
    for a in range(n):
        for b in range(a+1,n+1):
            blocks[t[a:b]].update(range(a,b))
    weight = {i:F(i%4+1,10) for i in range(n)}
    for P in sorted(blocks.values(),key=len):
        if sum(weight[p] for p in P)<1:
            weight[min(P)] = F(1)
    assert all(sum(weight[p] for p in P)>=1 for P in blocks.values())
    weight[-1]=weight[n]=F(1)
    return weight


def rays(t,d,side):
    def block(a,b):
        return bytes(t[i] if 0<=i<len(t) else 0 for i in range(a,b))
    if side=='forward':
        return {p:block(p+1,p+d+1) for p in range(-1,len(t)+1)}
    if side=='backward':
        return {p:block(p-d,p) for p in range(-1,len(t)+1)}
    return {p:block(p-d,p+d+1) for p in range(-1,len(t)+1)}


def distribution(t,d,side,mu,counts):
    r = rays(t,d,side)
    h = 4*d
    pad = bytes(h)
    full = pad+t+pad
    masters = {full[j:j+h] for j in range(len(full)-h+1)}
    grouped = {frozenset(p for p,x in r.items() if x in W) for W in masters}
    groups = sorted((tuple(sorted(G)) for G in grouped if G))
    mass = sum(mu.values())
    x = [float(mass)/len(groups)]*len(groups)
    for _ in range(4000):
        z = {p:0.0 for p in r}
        for G,w in zip(groups,x):
            for p in G:
                z[p] += w
        gradients = [sum(float(mu[p])/z[p] for p in G) for G in groups]
        if max(gradients)<=1.07:
            break
        x = [a*b for a,b in zip(x,gradients)]
    # The certificate below is checked independently of the numerical updates.
    numerators = [max(1,round(a*10**8)) for a in x]
    shares = [mass*a/sum(numerators) for a in numerators]
    assert sum(shares)==mass
    z = {p:sum(a for a,G in zip(shares,groups) if p in G) for p in mu}
    assert all(0 < z[p] <= mass for p in mu)
    for W in masters:
        assert sum(mu[p]/z[p] for p in mu if r[p] in W)<=F(9,8)
        counts['rational master tests'] += 1
    return z


def check():
    counts = Counter()
    rnd = Random(930)
    texts = [bytes([1])*31,bytes([1,2])*24,
             bytes([1+(j.bit_count()%2) for j in range(64)]),
             bytes([1,2,2,3,1,3])*11,bytes(range(1,48))]
    for k in (2,3,5):
        texts.append(bytes(rnd.randint(1,k) for _ in range(50)))
    for t in texts:
        mu = fractional_marks(t)
        counts['nonintegral entries'] += sum(0 < a < 1 for a in mu.values())
        for side in ['forward','backward','center']:
            prev = None
            for d in (1,2,4,8,16):
                z = distribution(t,d,side,mu,counts)
                if prev is not None:
                    assert sum(mu[p]*z[p]/prev[p] for p in mu)<=3*F(9,8)*sum(mu.values())
                    counts['scale comparisons'] += 1
                    counts['increases'] += sum(z[p]>prev[p] for p in mu)
                    counts['decreases'] += sum(z[p]<prev[p] for p in mu)
                prev = z
    print(dict(counts))


if __name__ == '__main__':
    check()
