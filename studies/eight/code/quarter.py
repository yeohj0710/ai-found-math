"""A 90-degree invariant packing of nine disks has product below or equal to 6^(-9)."""
from math import isqrt,prod
from pathlib import Path
if not __debug__:raise RuntimeError('assertions required')
B=1<<26;h=B//2
def witness():
 from fractions import Fraction as Q
 q=[[Q(v) for v in row.split()] for row in Path(__file__).with_name('nine.txt').read_text().splitlines()]
 assert len(q)==9
 for i,(x,y,r) in enumerate(q):
    assert 0<r<=min(x,y,1-x,1-y)
    for u,v,s in q[:i]:
        assert (x-u)**2+(y-v)**2>=(r+s)**2
 p=prod(r for x,y,r in q)
 assert p>Q('1.008918e-7')
 print('Witness',float(p))
def search():
 # Arrays store lower bounds, all axes with lengths z or 2z.
 stack=[([0]*5,0)];count=depth=0
 while stack:
    lo,d=stack.pop();count+=1;depth=max(d,depth)
    if count>6000000:raise ValueError((depth,d,lo))
    x,y,u,v,c=lo
    w=h>>(d//5);j=d%5
    X,Y,U,V,C=[t+(w//2 if k<j else w) for k,t in enumerate(lo)]
    if y>X or v>U or u>X:continue
    U=min(U,X);Y=min(X,Y);V=min(U,V)
    R=X*X+Y*Y;S=U*U+V*V
    r=min(h-x,1+isqrt(R//2),1+isqrt(R)-c)
    s=min(h-u,1+isqrt(S//2),1+isqrt(S)-c)
    if min(r,s)<=0:continue
    # Nearest cross-orbit center distance cannot exceed either distance.
    L=1+isqrt(min(max(X-u,U-x)**2+(Y+V)**2,max(X-v,V-x)**2+max(Y-u,U-y)**2))
    b=min(2*r,2*s,L)
    M=min(4*r*s,b*(2*L-b))
    if M**4*C*6**9 < (4**4)*B**9:continue
    # Relabel so that (a,b) is diagonal-like, (e,f) axis-like.
    if 1000*min(x,u)>=324*B and 1000*max(X,U)<=343*B and 6*C*1000<=1060*B:
        if (1000*y>=324*B and 1000*V<=10*B) or (1000*v>=324*B and 1000*Y<=10*B):
            if (157*s)**4*C*6**9 < 1000**4*B**5 and (157*r)**4*C*6**9 < 1000**4*B**5:
                continue
    if w<2:raise ValueError([a/B for a in lo])
    a=lo.copy();a[j]+=w//2
    stack.append((a,d+1));stack.append((lo,d+1))
 print('Boxes, depth',count,depth)
if __name__=='__main__':witness();search()
