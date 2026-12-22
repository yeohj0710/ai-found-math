"""Python 3.9+, no third party modules, no network. Keep assertions on."""
from fractions import Fraction as Q
from math import isqrt,prod
from itertools import permutations,combinations,product
from pathlib import Path
from functools import lru_cache
home=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("assertions required")
n=7
edges=list(combinations(range(n),2))
# rounded witness, shrink all radii by 2e-15
seed=[Q(s) for s in (home/'ref.txt').read_text().split()]
assert len(seed)==41
z0=seed[:21];mu0=seed[21:]
xy=lambda i:z0[3*i:3*i+2]
r0=z0[2::3]
R=[r-Q(2,10**15) for r in r0]
def dist2(i,j):return sum((a-b)**2 for a,b in zip(xy(i),xy(j)))
assert all(r>0 and all(r<=a<=1-r for a in xy(i)) for i,r in enumerate(R))
assert all(dist2(i,j)>=(R[i]+R[j])**2 for i,j in edges)
lo=prod(R)
assert lo>Q("0.000006589530811104")
den=10**25
@lru_cache(None)
def normup(k):
    v=(1-k)**2+k*k
    return Q(1+isqrt((v.numerator*den*den)//v.denominator),den)
def orbit(p):
 for tr,rx,ry in product(range(2),repeat=3):
    a=[0]*7
    for i,j in enumerate(p):
        x=6-i if rx else i;y=6-j if ry else j
        if tr:x,y=y,x
        a[x]=y
    yield tuple(a)
def roots():
 return [p for p in permutations(range(7)) if p==min(orbit(p))]
class Reader:
 def __init__(self):
    self.rows=iter((home/'final.txt').read_text().splitlines())
    self.count=0;self.close=[];self.worst=0;self.depth=0
 def run(self):
    for p in roots():
        assert next(self.rows)==''.join(map(str,p))
        self.parse(p,[(Q(0),Q(1))]*21,0)
    assert next(self.rows,None) is None
    print("roots, leaves, max depth, near:",len(roots()),self.count,self.depth,len(self.close))
    print("upper comparison (display only)",float(self.worst))
 def parse(self,p,intervals,d):
    kind,*rest=next(self.rows).split()
    if kind=='S':
        k,=map(int,rest);assert 0<=k<21
        a,b=intervals[k];m=Q(15,32) if (a,b)==(0,1) else Q(((a+b)*2**24)//1,2**25);assert a<m<b
        for u in [(a,m),(m,b)]:
            t=intervals.copy();t[k]=u;self.parse(p,t,d+1)
        return
    assert kind=='L' and len(rest)%2==0
    self.depth=max(d,self.depth);self.count+=1
    w=[0]*63
    for i,j in zip(rest[::2],rest[1::2]):
        k=int(i);assert 0<=k<63 and int(j)>=0
        w[k]=int(j)
    f=[[Q(0),Q(0)] for _ in range(7)];c=[Q(0)]*7;linear=[]
    for k,(i,j) in enumerate(edges):
        W,U,V=w[3*k:3*k+3];a,b=intervals[k]
        v=(normup(b)-normup(a))/(b-a);X=normup(a)-a*v;Y=X+v
        s=1 if p[j]>p[i] else -1
        linear.extend([(i,j,W,X,s*Y),(i,j,U,-a,s*(1-a)),(i,j,V,b,s*(b-1))])
        for u,force in enumerate([W*X-a*U+b*V,s*(W*Y+(1-a)*U-(1-b)*V)]):
            f[i][u]-=force;f[j][u]+=force
        c[i]+=W;c[j]+=W
    C=[a+abs(x)+abs(y) for a,(x,y) in zip(c,f)]
    assert min(C)>0
    g=sum(abs(x)+abs(y) for x,y in f)/14
    upper=g**7/prod(C);self.worst=max(self.worst,upper)
    if upper<lo:return
    assert p==(2,5,0,3,6,1,4)
    self.close.append((upper,g,f,C,linear))



walls=[(0,0,0),(1,0,0),(1,1,1),(2,1,0),(4,1,1),(5,0,1),(5,1,0),(6,0,1)]
active=[(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,5),(3,4),(3,5),(3,6),(4,6),(5,6)]
def locate(row,T):
    upper,g,f,C,linear=row
    assert g>0
    dd=Q(32,1000000);eps=Q(1,10**9)
    assert all(v*((7-v)/6)**6<lo/upper for v in (1-dd,1+dd))
    assert (1-eps/7)**7<lo/upper
    R=[g/a for a in C]
    M=[];B=[];radius=[]
    for i,pair in enumerate(f):
        for u,force in enumerate(pair):
            weight=abs(force)/g
            if weight<Q('1e-6'):continue
            v=[Q(0)]*14;v[2*i+u]=Q(1);M.append(v)
            B.append(1-R[i] if force>0 else R[i]);radius.append(dd*R[i]+eps/weight)
    for k,(i,j,w,x,y) in enumerate(linear):
        weight=w/g
        if weight<Q('1e-6'):continue
        v=[Q(0)]*14;v[2*j:2*j+2]=[x,y];v[2*i:2*i+2]=[-x,-y];M.append(v)
        value=R[i]+R[j] if k%3==0 else Q(0)
        B.append(value);radius.append(dd*value+eps/weight)
    coord=[x for i in range(7) for x in xy(i)]
    assert len(T)==14 and all(len(v)==len(M) for v in T)
    V=[[Q(x,10**10) for x in row] for row in T]
    E=mul(V,M)
    errs=[abs(dot(v,B)-coord[i])+dot([abs(u) for u in v],radius)+sum(abs(t-(i==j)) for j,t in enumerate(E[i])) for i,v in enumerate(V)]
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
 w=[Q(0)]*21
 H=[w.copy() for i in w];grad=w.copy();A=[];F=[]
 for i in range(2,21,3):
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
    [u+v for u,v in zip(H,T)]+[row+[Q(0)]*20 for row in A])

