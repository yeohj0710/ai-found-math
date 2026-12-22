from fractions import Fraction as F
from pathlib import Path
from math import ceil,prod
from itertools import combinations
from collections import Counter
def need(condition):
    if not condition:raise ValueError('proof failure')
P=F(512,3**23)
def long():
    # Sum bound 11/3, length-five X, and one or two extra chains.
    for name,A,B,C,classes in [
        ('disjoint',3,2,1,[(5,1,0),(4,0,1),(5,0,0)]),
        ('share2',2,1,1,[(2,1,1),(6,1,0),(6,0,0)]),
        ('share4',10,3,3,[(4,1,1),(2,1,0),(8,0,0)]),
        ('cross',12,7,3,[(2,1,1),(3,1,0),(6,0,1),(3,0,0)])]:
        product=prod((A+B*x+C*y)**k for k,x,y in classes)
        upper=((F(11,3)*A+B+C*(2 if name=='cross' else 1))/14)**14/product
        print(name,'upper/target',float(upper/P))
        need(upper<P)
def options(prefix,n,v,r):
    if not n:
        if v==1 and sum(F(4,a*a) for a in prefix)<=1:yield prefix
        return
    for i in range(prefix[-1] if prefix else 2,min(r//n,28)+1):
        if v%i==0 and i**n<=v and v*n**n<=r**n:
            yield from options(prefix+[i],n-1,v//i,r-i)
def check_short():
    x=Path('base.h').read_text().split('threshold[29]={')[1].split('}')[0]
    values=[int(w.replace('ULL','')) for w in x.split(',')]
    exact=[F(k,14)**14/P for k in range(29)]
    need([ceil(v) for v in exact]==values)
    need([k for k in range(1,29) if exact[k].denominator==1]==[28])
    need(list(options([],14,values[-1],112))==[[6]*5+[9]*9])
    need(F(1,183873397)<P)
def border(k,i,j):
    need(i in (0,k) or j in (0,k))
    if j not in (0,k):
        return [(y,x,a) for x,y,a in border(k,j,i)]
    w=k*k;v=k-1
    first=k if j==0 else 0
    out=[(n*k,j*v,k) for n in range(k)]
    out.extend((i*v,first+r*k,k) for r in range(v))
    out.extend((v*t+(k if t>=i else 0),first+v*r,v) for t in range(k) for r in range(k))
    return out
def canonical(t,w):
    s=[]
    for _ in range(4):
        s.extend([sorted(t),sorted((y,x,a) for x,y,a in t)])
        t=[(w-y-a,x,a) for x,y,a in t]
    return tuple(min(s))
def test(k):
    w=k*k
    forms=set();orbits=Counter()
    for i in range(k+1):
        for j in range(k+1):
            if i not in (0,k) and j not in (0,k):continue
            t=border(k,i,j)
            need(len(t)==k*k+2*k-1 and sum(a*a for x,y,a in t)==w*w)
            need(all(0<=x<=w-a and 0<=y<=w-a for x,y,a in t))
            for (x,y,a),(u,v,b) in combinations(t,2):
                need(x+a<=u or u+b<=x or y+a<=v or v+b<=y)
            forms.add(tuple(sorted(t)));orbits[canonical(t,w)]+=1
            if k==3:need(prod(F(a,w) for x,y,a in t)==P)
    need(len(forms)==4*k and len(orbits)==1+k//2)
    return forms
def tile(b,s,M=0,t=()):
    if b==s==0:
        need(M==2**81-1)
        yield tuple(sorted(t))
        return
    f=next(i for i in range(81) if not (M>>i&1));x,y=f%9,f//9
    for a,r in [(2,s),(3,b)]:
        if not r or max(x,y)+a>9:continue
        z=sum(((1<<a)-1)<<(f+9*i) for i in range(a))
        if not z&M:yield from tile(b-(a==3),s-(a==2),M|z,t+((x,y,a),))
if __name__=='__main__':
    long();check_short()
    need(test(3)==set(tile(5,9)))
    for k in range(4,15):test(k)
    print('Integer thresholds, equality, 12 exact tilings and general construction examples passed.')
