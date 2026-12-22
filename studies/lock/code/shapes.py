from orbits import U,left,right,need,product
from collections import Counter
import json
def wall(p,t):
    out=[]
    for i,k in enumerate(t):
        w=left[ord(k)-65]
        x=y=0
        for j,(a,b,c,z) in enumerate(out):
            if p[j]<p[i]:x=max(x,a+c)
            else:y=max(y,b+c)
        need(max(x,y)+w<=U)
        out.append((x,y,w,k))
    return out
def normal(a):
    for i in range(4):
        yield tuple(sorted(a))
        yield tuple(sorted((y,x,w,k) for x,y,w,k in a))
        a=[(y,U-x-w,w,k) for x,y,w,k in a]
# Every candidate coordinate is a subset sum of lengths, or 1 minus such a sum.
# Compare them at both endpoints. Equalities persist and no order changes.
values=set()
for row in product(*[range(n+1) for n in (1,3,2,1,4,2)]):
    x,y=[sum(z*k for z,k in zip(row,t)) for t in (left,right)]
    values.add((x,y));values.add((U-x,U-y))
seq=sorted(values)
need(all(u<x and v<y for (u,v),(x,y) in zip(seq,seq[1:])))
shapes={};slack=Counter()
for line in open('feasible.txt'):
    word,t=line.split()
    p=[int(x,13) for x in word]
    a=wall(p,t)
    b=wall([12-z for z in p[::-1]],t[::-1])[::-1]
    delta=[(U-x-u-w,U-y-v-w) for (x,y,w,k),(u,v,_,_) in zip(a,b)]
    need(all(min(d)>=0 for d in delta))
    slack[sum(x>0 for d in delta for x in d)]+=1
    shapes.setdefault(min(normal(a)),[word,t])
need(slack=={0:29260} and len(shapes)==2)
from check import shape,Q
def direct(swap):
    a,b,c,d,e,f=left
    rows=[]
    for x,y,w,label in shape(13,Q(left[4],U)):
        if swap:
            y={'C':a+d,'D':a,'E':int(U*y)+f,'F':b}.get(label,int(U*y))
        else:y=int(U*y)
        rows.append((int(U*x),y,int(U*w),label))
    return min(normal(rows))
need(set(shapes)=={direct(False),direct(True)})
print(len(shapes),slack)
open('examples.json','w').write(json.dumps(list(shapes.values())))
