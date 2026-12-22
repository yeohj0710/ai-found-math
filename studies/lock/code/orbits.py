"""Independent verification of the tight coefficient assignments and their attainability."""
from check import Q,need,sides
from collections import Counter
from itertools import product
from math import prod
def transforms(p):
    for q in (p,tuple(p.index(i) for i in range(13))):
        for a in (q,q[::-1]):
            yield a
            yield tuple(12-i for i in a)
def indices(m):return [i for i in range(13) if m>>i&1]
def chain(p,m):
    vals=[p[i] for i in indices(m)]
    need(sorted(vals) in (vals,vals[::-1]))
def prove(p,row):
    *masks,A,B,C,D,E,F,pair=row
    need(len(masks)==6 and all(0<x<8192 for x in row))
    need([k.bit_count() for k in [A,B,C,D,E,F]]==[1,3,2,1,4,2])
    need(A|B|C|D|E|F==8191 and E&pair==pair and pair.bit_count()==2)
    labels=''.join('ABCDEF'[j] for i in range(13) for j,m in enumerate([A,B,C,D,E,F]) if m>>i&1)
    chain(p,A|B);chain(p,D|F);chain(p,C|pair);chain(p,C|(E^pair))
    for i in indices(C):chain(p,A|D|(1<<i))
    cnt=Counter()
    for j,m in enumerate(masks):
        need((m&E).bit_count()==2 and (m&F).bit_count()==1 and m&(E|F)==m)
        chain(p,m|(1<<indices(B)[j//2]))
        cnt.update(indices(m))
    need(cnt==Counter({i:3 for i in indices(E|F)}))
    return labels
U=10**14
def lengths(z):
    a=sides(Q(z,U))
    need(all((x*U).denominator==1 for x in a))
    return [int(x*U) for x in a]
left,right=map(lengths,[24579197756129,24579197756130])
def sign(x):return (x>0)-(x<0)
for row in product(*[range(n+1) for n in (1,3,2,1,4,2)]):
    lo,hi=[sum(x*k for x,k in zip(length,row))-U for length in (left,right)]
    need(sign(lo)==sign(hi))
def corners(p,labels):
    X=[];Y=[]
    for i,k in enumerate(labels):
        w=left[ord(k)-65]
        x=y=0
        for j in range(i):
            if p[j]<p[i]:x=max(x,X[j])
            else:y=max(y,Y[j])
        if max(x,y)+w>U:return False
        X.append(x+w);Y.append(y+w)
    return True
def run():
    seen=set();counts=Counter();examples=[]
    for line in open('witness.txt',encoding='ascii'):
        t,*raw=line.split();p=tuple(int(x,13) for x in t)
        need(sorted(p)==list(range(13)) and p not in seen)
        up=[];down=[]
        for i,v in enumerate(p):
            up.append(1+max([up[j] for j in range(i) if p[j]<v]+[0]))
            down.append(1+max([down[j] for j in range(i) if p[j]>v]+[0]))
        need(max(up+down)<=4)
        orbit=set(transforms(p));need(min(orbit)==p);seen.add(p)
        labels=prove(p,list(map(int,raw)))
        ok=corners(p,labels)
        counts[ok,len(orbit)]+=1
        if ok:examples.append(t+' '+labels)
    need(len(seen)==29522 and sum(k*v for (o,k),v in counts.items())==236176)
    print(counts,len(examples),sum(k*v for (o,k),v in counts.items() if o))
    open('feasible.txt','w',encoding='ascii').write('\n'.join(examples)+'\n')
if __name__=='__main__':run()
