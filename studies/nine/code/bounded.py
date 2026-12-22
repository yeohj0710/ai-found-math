"""Python 3.9+, no third party modules, no network. Keep assertions on."""
from fractions import Fraction as Q
from math import isqrt,prod
from itertools import permutations,combinations,product
from pathlib import Path
from functools import lru_cache
home=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("assertions required")
n=9
edges=list(combinations(range(n),2))
# rounded witness, shrink all radii by 2e-15
seed=[Q(s) for s in (home/'ref.txt').read_text().split()]
assert len(seed)==53
z0=seed[:27];mu0=seed[27:]
xy=lambda i:z0[3*i:3*i+2]
r0=z0[2::3]
R=[r-Q(2,10**15) for r in r0]
def dist2(i,j):return sum((a-b)**2 for a,b in zip(xy(i),xy(j)))
assert all(r>0 and all(r<=a<=1-r for a in xy(i)) for i,r in enumerate(R))
assert all(dist2(i,j)>=(R[i]+R[j])**2 for i,j in edges)
lo=prod(R)
assert lo>Q("0.00000010089181385480")
D=2**25;S=10**25;T=S*D
@lru_cache(None)
def chord(l,r):
 def top(x):return 1+isqrt(S*S*(x*x+(D-x)**2))
 u,v=top(l),top(r)
 return -((l*v-r*u)//(r-l)),-(((D-r)*u-(D-l)*v)//(r-l))
def orbit(p):
 for tr,rx,ry in product(range(2),repeat=3):
    a=[0]*9
    for i,j in enumerate(p):
        x=8-i if rx else i;y=8-j if ry else j
        if tr:x,y=y,x
        a[x]=y
    yield tuple(a)
def roots():
 return [p for p in permutations(range(9)) if p==min(orbit(p))]
class Reader:
 def __init__(self):
    self.rows=iter((home/'forest.txt').read_text().splitlines())
    self.count=0;self.close=[];self.worst=0;self.depth=0
 def run(self):
    reps=roots()
    for p in reps:
        assert next(self.rows)==''.join(map(str,p))
        self.parse(p,[(0,D)]*36,0)
    assert next(self.rows,None) is None
    print("roots, leaves, max depth, near:",len(reps),self.count,self.depth,len(self.close))
    print("upper comparison (display only)",float(self.worst))
 def parse(self,p,intervals,d):
    kind,*rest=next(self.rows).split()
    if kind=='S':
        k,=map(int,rest);assert 0<=k<36
        a,b=intervals[k];m=D*15//32 if (a,b)==(0,D) else (a+b)//2;assert a<m<b
        for u in [(a,m),(m,b)]:
            t=intervals.copy();t[k]=u;self.parse(p,t,d+1)
        return
    assert kind=='L' and len(rest)%2==0
    self.depth=max(d,self.depth);self.count+=1
    w=[0]*108
    for i,j in zip(rest[::2],rest[1::2]):
        k=int(i);assert 0<=k<108 and int(j)>=0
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
    upper=Q(g**9,18**9*prod(C));self.worst=max(self.worst,upper)
    if upper<lo:return
    assert p==(0,7,4,8,2,5,6,1,3)
    self.close.append((upper,Q(g,18),f,C,[(i,j,m,Q(x,T),Q(y,T),flag) for i,j,m,x,y,flag in linear]))
walls=[(0,0,0),(0,1,0),(1,0,0),(1,1,1),(2,0,0),(3,1,1),(4,1,0),(6,0,1),(6,1,1),(7,0,1),(7,1,0),(8,0,1)]
active=[(0,2),(0,4),(1,2),(1,3),(2,4),(2,5),(3,5),(3,6),(4,5),(4,7),(5,6),(5,8),(6,8),(7,8)]
def upnorm(h,m):
 t=sum((x-m)**2 for x in h)
 return Q(isqrt(t.numerator*10**28//t.denominator)+1,10**14)
def locate(row):
    upper,g,f,C,linear=row
    assert g>0
    dd=Q(86,1000000);eps=Q(4,10**9)
    assert all(v*((9-v)/8)**8<lo/upper for v in (1-dd,1+dd))
    assert (1-eps/9)**9<lo/upper
    assert 2*(1+dd)**2*(upper/lo-1)<Q(91,10**6)**2
    R=[g/a for a in C]
    M=[];B=[];A=[];slack=[]
    for i,pair in enumerate(f):
        for u,force in enumerate(pair):
            weight=abs(force)/g
            if weight<Q('.005'):continue
            v=[Q(0)]*18;v[2*i+u]=Q(1);M.append(v)
            B.append(1-R[i] if force>0 else R[i]);A.append([R[j]*(j==i)*(-1 if force>0 else 1) for j in range(n)]);slack.append(eps/weight)
    for k,(i,j,w,x,y,flag) in enumerate(linear):
        weight=w/g
        if weight<Q('.005'):continue
        v=[Q(0)]*18;v[2*j:2*j+2]=[x,y];v[2*i:2*i+2]=[-x,-y];M.append(v)
        value=R[i]+R[j] if flag else Q(0)
        B.append(value);A.append([R[k]*(k in (i,j))*flag for k in range(n)]);slack.append(eps/weight)
    coord=[x for i in range(9) for x in xy(i)]
    def rounded(H,p):
        return [[Q(round(u*p),p) for u in v] for v in H]
    W=rounded(M,10**10)
    V=rounded(mul(inv(mul(tr(W),W)),tr(W)),10**11)
    I=unit(18);E=mul(V,M)
    errs=[]
    for i,(v,h) in enumerate(zip(V,mul(V,A))):
        err=sum(abs(t-u) for t,u in zip(I[i],E[i]))
        err+=abs(dot(v,B)-coord[i])
        err+=max(abs(t*u) for t,u in zip(v,slack))
        m=sum(h)/n
        err+=eps*abs(m)+Q(91,10**6)*upnorm(h,m)
        errs.append(err)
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
def system(z,m):
 # negative log-product gradient plus weighted constraint gradients
 w=[Q(0)]*27
 H=[w.copy() for i in w];grad=w.copy();A=[];F=[]
 for i in range(2,27,3):
    H[i][i]=1/z[i]**2;grad[i]=-1/z[i]
 for i,u,b in walls:
    row=w.copy();row[3*i+u]=Q(2*b-1);row[3*i+2]=Q(1)
    A.append(row);F.append(dot(row,z)-b)
 for i,j in active:
    row=w.copy()
    for u in range(3):
        l=3*i+u;r=3*j+u;s=1 if u==2 else -1
        row[l]=s*z[l]+z[r];row[r]=s*row[l]
        H[l][l]+=s*m[len(A)];H[r][r]+=s*m[len(A)]
        H[l][r]+=m[len(A)];H[r][l]+=m[len(A)]
    A.append(row);F.append(dot(row,z)/2)
 T=tr(A)
 return ([x+dot(row,m) for x,row in zip(grad,T)]+F,
    [u+v for u,v in zip(H,T)]+[row+[Q(0)]*26 for row in A])

