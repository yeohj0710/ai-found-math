"""Independent integer verification, for the two stated boxes only.
p is odd and all its prime factors exceed 200. gcd(x,p)=1, 0<c<=x.
Run python -B check_boxes.py.
"""
from pathlib import Path
from collections import Counter
from math import gcd,isqrt
import json
def F(i):
    assert 0<abs(i)<2200
    return 2500+i
def W(i):
    assert 1<=i<=100
    return 6000+i
def G(q,r):
    assert 2<=q<=200 and 0<=r<q and all(q%j for j in range(2,isqrt(q)+1))
    return 9000+q*q+r

def disjunction(i,b,j,d,s,t,P,C):
    # Four corners, in units x. Denominator = i+bP, step = j+dP.
    assert t==1 and s in (-1,0,1)
    det=abs(i*d-j*b)
    assert 0<det<=20000
    events=set()
    for q in range(2,201):
        if det%q==0:
            while det%q==0:det//=q
            for r in range(q):
                if (i*r+b)%q==0 and (j*r+d)%q==0:
                    events.add(G(q,r))
    assert det==1
    corners=[(p,p-c,i+b*p,j+d*p) for p in P for c in (0,C)]
    # p, 2N, D, step (all scaled by x)
    assert min(r[2] for r in corners)>0
    poss=set()
    # If v=k*step+z*D, then |k|N < D + |s|p and |z|D < p+|k|*|step|.
    K=max((2*(D+abs(s)*p)-1)//T for p,T,D,a in corners)
    for k in range(-K,K+1):
        Z=max((p+abs(k*a)-1)//D for p,T,D,a in corners)
        for z in range(-Z,Z+1):
            m=k*j+z*i
            if not m:continue  # multiple of p
            vals=[]
            for p,T,D,a in corners:
                v=k*a+z*D
                vals.append((v,p-v,2*D-2*s*v+k*T,2*D+2*s*v-k*T))
            if all(max(row)>0 for row in zip(*vals)):
                poss.add(F(m))
    return poss|events

def verify(L,H,C):
    path=Path(__file__).with_name('box'+str(L)+'.jsonl')
    header,*lines=map(json.loads,path.read_text(encoding='ascii').splitlines())
    assert header[:3]==[L,H,C] and 0<C and L>17*C
    J=header[3]
    assert J==sorted(set(J)) and 1<=min(J)<=max(J)<=100
    db=[];stat=Counter()
    for raw,(kind,*args) in lines:
        cl=set(raw);stat[kind]+=1
        assert 0 not in cl and not any(-a in cl for a in cl)
        if kind=='rup':
            # The cited clauses are an unordered set. Propagate to a conflict.
            assert args and all(type(r) is int and 0<=r<len(db) for r in args)
            false=set(cl)
            while True:
                pool=[db[r]-false for r in args]
                if not all(pool):break
                forces={next(iter(z)) for z in pool if len(z)==1}
                if any(-z in forces for z in forces):break
                new={-z for z in forces}-false
                assert new
                false.update(new)
        elif kind=='hyp':assert cl=={F(-8)}
        elif kind=='ban':
            k,=args
            assert k in J and cl=={-W(k)}
        elif kind=='W':
            j,=args
            assert abs(j)<=100 and cl=={-F(j),-F(2*j),-F(-2*j),W(abs(j))}
        elif kind=='g':
            q,r,t=args
            assert r!=t and cl=={-G(q,r),-G(q,t)}
        elif kind in ('low','multi','empty'):
            j=args[0]
            assert 0<abs(j)<=100
            forms=[b for b in range(-5,6) if all(0<=j+b*p and 2*(j+b*p)<=p-C for p in (L,H))]
            assert len(forms)==1
            U=[(p,j+forms[0]*p)for p in (L,H)]
            if kind=='low':
                assert all(4*v+3*C<=p for p,v in U) and cl=={F(j),F(2*j)}
            if kind=='multi':
                assert all(v>0 for p,v in U)
                assert cl=={F(k*j) for k in range(1,1+max((p-1)//v for p,v in U))}
            if kind=='empty':
                k=args[1]
                assert all(v>=C for p,v in U) and abs(k)==2*abs(j) and cl=={F(j),F(-j),F(k)}
        elif kind=='time':
            req=disjunction(*args,(L,H),C)
            assert req<=cl,(args,req-cl,cl)
        else:raise ValueError(kind)
        db.append(cl)
    assert db[-1]==set()
    print(path.name,'interval',L,H,'indices',len(J),dict(stat),'PASS')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    verify(75,77,1)
    verify(91,93,1)
