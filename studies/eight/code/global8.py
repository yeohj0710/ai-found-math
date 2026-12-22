"""Python 3.9+, no third party modules, no network. Keep assertions on."""
from fractions import Fraction as Q
from math import isqrt,prod
from itertools import permutations,combinations,product
from pathlib import Path
from functools import lru_cache
home=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("assertions required")
n=8
edges=list(combinations(range(n),2))
# Exact radii a=(sqrt(2)-1)/2, b=sqrt(2)-1/2-sqrt(2-sqrt(2)).
def bounds(v):
 D=10**36
 t=isqrt(v.numerator*D*D//v.denominator)
 return Q(t,D),Q(t+1,D)
sl,sh=bounds(Q(2))
a=(sl-1)/2;b=sl-Q(1,2)-bounds(2-sl)[1]
assert 0<(sh-1)/2-a<Q('1e-34') and 0<sh-Q(1,2)-bounds(2-sh)[0]-b<Q('1e-34')
h=Q(1,2)
P=[(b,b,b),(b,1-b,b),(a,h,a),(h,a,a),(h,1-a,a),(1-a,h,a),(1-b,b,b),(1-b,1-b,b)]
z0=sum(map(list,P),[]);xy=lambda i:P[i][:2];r0=z0[2::3]
lo=(a*b)**4*(1-Q(2,10**7))
D=2**25;S=10**25;T=S*D
@lru_cache(None)
def chord(l,r):
 def top(x):return 1+isqrt(S*S*(x*x+(D-x)**2))
 u,v=top(l),top(r)
 return -((l*v-r*u)//(r-l)),-(((D-r)*u-(D-l)*v)//(r-l))
def orbit(p):
 for tr,rx,ry in product(range(2),repeat=3):
    a=[0]*8
    for i,j in enumerate(p):
        x=7-i if rx else i;y=7-j if ry else j
        if tr:x,y=y,x
        a[x]=y
    yield tuple(a)
def roots():
 return [p for p in permutations(range(8)) if p==min(orbit(p))]
class Reader:
 def __init__(self):
    self.rows=iter((home/'stable.txt').read_text().splitlines())
    self.count=0;self.close=[];self.worst=0;self.depth=0
 def run(self):
    for p in roots():
        assert next(self.rows)==''.join(map(str,p))
        self.parse(p,[(0,D)]*28,0)
    assert next(self.rows,None) is None
    print("roots, leaves, max depth, near:",len(roots()),self.count,self.depth,len(self.close))
    print("upper comparison (display only)",float(self.worst))
 def parse(self,p,intervals,d):
    kind,*rest=next(self.rows).split()
    if kind=='S':
        k,=map(int,rest);assert 0<=k<28
        a,b=intervals[k];m=D*15//32 if (a,b)==(0,D) else (a+b)//2;assert a<m<b
        for u in [(a,m),(m,b)]:
            t=intervals.copy();t[k]=u;self.parse(p,t,d+1)
        return
    assert kind=='L' and len(rest)%2==0
    self.depth=max(d,self.depth);self.count+=1
    w=[0]*84
    for i,j in zip(rest[::2],rest[1::2]):
        k=int(i);assert 0<=k<84 and int(j)>=0
        w[k]=int(j)
    f=[[0,0] for _ in range(n)];c=[0]*n;linear=[]
    for k,(i,j) in enumerate(edges):
        W,U,V=w[3*k:3*k+3]
        if W==U==V==0:continue
        l,r=intervals[k]
        X,Y=chord(l,r)
        s=1 if p[j]>p[i] else -1
        for m,x,y,distance in [(W,X,s*Y,1),(U,-l*S,s*(D-l)*S,0),(V,r*S,s*(r-D)*S,0)]:
            if m:linear.append((i,j,m*T,x,y,distance))
        for u,force in enumerate([W*X+S*(r*V-l*U),s*(W*Y+S*((D-l)*U-(D-r)*V))]):
            f[i][u]-=force;f[j][u]+=force
        c[i]+=W*T;c[j]+=W*T
    C=[a+abs(x)+abs(y) for a,(x,y) in zip(c,f)]
    assert min(C)>0
    g=sum(abs(x)+abs(y) for x,y in f)
    upper=Q(g**8,16**8*prod(C));self.worst=max(self.worst,upper)
    if upper<lo:return
    rank=[0,0,1,2,2,3,4,4]
    index=[(0,0),(0,4),(1,2),(2,1),(2,3),(3,2),(4,0),(4,4)]
    perm=[index.index((rank[i],rank[j])) for i,j in enumerate(p)]
    assert sorted(perm)==list(range(n))
    order=[perm.index(i) for i in range(n)]
    self.close.append((upper,Q(g,16),[f[i] for i in order],[C[i] for i in order],[(perm[i],perm[j],m,Q(x,T),Q(y,T),flag) for i,j,m,x,y,flag in linear]))
walls=[(0,0,0),(0,1,0),(1,0,0),(1,1,1),(2,0,0),(3,1,0),(4,1,1),(5,0,1),(6,0,1),(6,1,0),(7,0,1),(7,1,1)]
active=[(0,2),(0,3),(1,2),(1,4),(2,3),(2,4),(3,5),(3,6),(4,5),(4,7),(5,6),(5,7)]
def locate(row):
    upper,g,f,C,linear=row
    assert g>0
    dd=Q(7,10000);eps=Q(25,10**8)
    assert all(v*((8-v)/7)**7<lo/upper for v in (1-dd,1+dd))
    assert (1-eps/8)**8<lo/upper
    R=[g/a for a in C]
    M=[];B=[];radius=[]
    for i,pair in enumerate(f):
        for u,force in enumerate(pair):
            weight=abs(force)/g
            if weight<Q('.01'):continue
            v=[Q(0)]*16;v[2*i+u]=Q(1);M.append(v)
            B.append(1-R[i] if force>0 else R[i]);radius.append(dd*R[i]+eps/weight)
    for k,(i,j,w,x,y,flag) in enumerate(linear):
        weight=w/g
        if weight<Q('.01'):continue
        v=[Q(0)]*16;v[2*j:2*j+2]=[x,y];v[2*i:2*i+2]=[-x,-y];M.append(v)
        value=R[i]+R[j] if flag else Q(0)
        B.append(value);radius.append(dd*value+eps/weight)
    coord=[x for i in range(8) for x in xy(i)]
    V=mul(inv(mul(tr(M),M)),tr(M))
    assert mul(V,M)==unit(16)
    errs=[abs(dot(v,B)-coord[i])+dot([abs(u) for u in v],radius) for i,v in enumerate(V)]
    return max(errs+[abs(x-y)+dd*x for x,y in zip(R,r0)])
def tr(M):return [list(col) for col in zip(*M)]
def dot(v,w):return sum(a*b for a,b in zip(v,w))
def mul(M,N):
 T=tr(N)
 return [[dot(v,w) for w in T] for v in M]
def unit(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def inv(M):
 n=len(M);Id=unit(n)
 a=[list(u)+list(v) for u,v in zip(M,Id)]
 for i in range(n):
    k=next(k for k in range(i,n) if a[k][i])
    a[i],a[k]=a[k],a[i]
    a[i]=[x/a[i][i] for x in a[i]]
    for l in range(n):
        if l==i or not a[l][i]:continue
        a[l]=[x-a[l][i]*y for x,y in zip(a[l],a[i])]
 assert [u[:n] for u in a]==Id
 T=[u[n:] for u in a]
 assert mul(T,M)==Id
 return T
def inf(M):return max(sum(map(abs,row)) for row in M)
