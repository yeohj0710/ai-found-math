"""Python 3.9+, no third party modules, no network. Keep assertions on."""
from fractions import Fraction as Q
from math import isqrt,prod
from itertools import permutations,combinations,product
from pathlib import Path
from functools import lru_cache
home=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("assertions required")
n=5
edges=list(combinations(range(n),2))
# rounded witness, shrink all radii by 2e-15
seed=[Q(s) for s in (home/'ref.txt').read_text().split()]
assert len(seed)==29
z0=seed[:15];mu0=seed[15:]
xy=lambda i:z0[3*i:3*i+2]
r0=z0[2::3]
R=[r-Q(2,10**15) for r in r0]
def dist2(i,j):return sum((a-b)**2 for a,b in zip(xy(i),xy(j)))
assert all(r>0 and all(r<=a<=1-r for a in xy(i)) for i,r in enumerate(R))
assert all(dist2(i,j)>=(R[i]+R[j])**2 for i,j in edges)
lo=prod(R)
assert lo>Q("0.0004298608382978")
den=10**25
@lru_cache(None)
def normup(k):
    v=(1-k)**2+k*k
    return Q(1+isqrt((v.numerator*den*den)//v.denominator),den)
def orbit(p):
 for tr,rx,ry in product(range(2),repeat=3):
    a=[0]*5
    for i,j in enumerate(p):
        x=4-i if rx else i;y=4-j if ry else j
        if tr:x,y=y,x
        a[x]=y
    yield tuple(a)
def roots():
 return [p for p in permutations(range(5)) if p==min(orbit(p))]
class Reader:
 def __init__(self):
    self.rows=iter((home/'fine.txt').read_text().splitlines())
    self.count=0;self.close=[];self.worst=0;self.depth=0
 def run(self):
    for p in roots():
        assert next(self.rows)==''.join(map(str,p))
        self.parse(p,[(Q(0),Q(1))]*10,0)
    assert next(self.rows,None) is None
    print("roots, leaves, max depth, near:",len(roots()),self.count,self.depth,len(self.close))
    print("upper comparison (display only)",float(self.worst))
 def parse(self,p,intervals,d):
    kind,*rest=next(self.rows).split()
    if kind=='S':
        k,=map(int,rest);assert 0<=k<10
        a,b=intervals[k];m=(a+b)/2
        for u in [(a,m),(m,b)]:
            t=intervals.copy();t[k]=u;self.parse(p,t,d+1)
        return
    assert kind=='L' and len(rest)%2==0
    self.depth=max(d,self.depth);self.count+=1
    w=[0]*30
    for i,j in zip(rest[::2],rest[1::2]):
        k=int(i);assert 0<=k<30 and int(j)>=0
        w[k]=int(j)
    f=[[Q(0),Q(0)] for _ in range(5)];c=[Q(0)]*5;linear=[]
    for k,(i,j) in enumerate(edges):
        W,U,V=w[3*k:3*k+3];a,b=intervals[k]
        v=(normup(b)-normup(a))/(b-a);X=normup(a)-a*v;Y=X+v
        s=1 if p[j]>p[i] else -1
        linear.append((W,X,s*Y))
        for u,force in enumerate([W*X-a*U+b*V,s*(W*Y+(1-a)*U-(1-b)*V)]):
            f[i][u]-=force;f[j][u]+=force
        c[i]+=W;c[j]+=W
    C=[a+abs(x)+abs(y) for a,(x,y) in zip(c,f)]
    assert min(C)>0
    g=sum(abs(x)+abs(y) for x,y in f)/10
    upper=g**5/prod(C);self.worst=max(self.worst,upper)
    if upper<lo:return
    assert p==(0,4,2,3,1)
    self.close.append((upper,g,f,C,linear))


walls=[(i,u,b) for i,x,y in [(0,0,0),(1,0,1),(3,1,1),(4,1,0)] for u,b in enumerate([x,y])]
active=[(0,2),(1,2),(1,3),(2,3),(2,4),(3,4)]
def localize(row):
 upper,g,f,C,linear=row
 # v_i = C_i r_i/g; sum <=5, product >=lo/upper
 assert g>0
 eps=Q(4,100000)
 assert all(v*((5-v)/4)**4<lo/upper for v in (1-eps,1+eps))
 slack=Q(1,10**9)
 assert (1-slack/5)**5<lo/upper
 dr=[abs(g/C[i]-r0[i])+eps*g/C[i] for i in range(5)]
 dz=[None]*15;dz[2::3]=dr
 for i,u,b in walls:
    F=(2*b-1)*f[i][u];assert F>0
    dz[3*i+u]=abs(xy(i)[u]-(b+(1-2*b)*r0[i]))+dr[i]+slack*g/F
 # Two independent strokes toward disk 2. Center in two strips.
 strips=[]
 for i in (0,1):
    W,X,Y=linear[edges.index((i,2))]
    assert W>0
    diff=X*(xy(2)[0]-xy(i)[0])+Y*(xy(2)[1]-xy(i)[1])-r0[2]-r0[i]
    err=abs(diff)+abs(X)*dz[3*i]+abs(Y)*dz[3*i+1]+dr[2]+dr[i]+slack*g/W
    strips.append((X,Y,err))
 (x,y,e),(u,v,h)=strips
 dz[6]=(abs(v)*e+abs(y)*h)/abs(x*v-y*u)
 dz[7]=(abs(u)*e+abs(x)*h)/abs(x*v-y*u)
 return dz
def locate(a):
 bounds=[max(x) for x in zip(*(localize(row) for row in a.close))]
 print('radius/position enclosure (display only)',[round(float(x)*1e6,3) for x in bounds])
 return bounds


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
 w=[Q(0)]*15
 H=[w.copy() for i in w];grad=w.copy();A=[];F=[]
 for i in range(2,15,3):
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
    [u+v for u,v in zip(H,T)]+[row+[Q(0)]*14 for row in A])
def kkt():
 d=Q(1,10000)
 assert min(r0)-d>Q('.146')
 assert min(mu0)>Q('.22') and max(mu0)<6
 for i,u,b in product(range(5),range(2),range(2)):
    if (i,u,b) not in walls:
        assert abs(xy(i)[u]-b)-r0[i]>2*d
 for i,j in edges:
    if (i,j) not in active:
        assert dist2(i,j)>(r0[i]+r0[j]+5*d)**2
 assert max(sum(i in e for e in active) for i in range(5))<=4
 F,J=system(z0,mu0)
 assert max(map(abs,F))<Q('1e-14')
 A=[row[15:] for row in J[:15]]
 L=mul(inv(mul(tr(A),A)),tr(A))
 assert inf(L)<7 and mul(L,A)==unit(14)
 assert Q('.146')**(-2)<47 and 2*Q('.146')**(-3)<650
 assert 7*8*d<1 and 7*(Q('1e-14')+(47+8*6)*d)/(1-7*8*d)<Q('.07')
 V=inv(J)
 for r,t,b in [(V[:15],0,Q('.2')),(V[:15],15,9),(V[15:],0,9),(V[15:],15,210)]:
    assert inf([v[t:t+15] for v in r])<b
 a=650*d+8*700*d+8*d*700;b=12*d
 assert max(Q('.2')*a+9*b,(9*a+210*b)/700)<Q('.26')
 assert max(Q('.2')+9,(Q(9)+210)/700)<10
 return V
def sharpen(V):
 z=seed.copy()
 # Fixed inverse, exact arithmetic with intermediate rounding
 D=10**100
 for k in range(7):
    F,_=system(z[:15],z[15:])
    z=[Q(round((a-dot(row,F))*D),D) for a,row in zip(z,V)]
    assert all(abs(a-b)<Q('1e-11') for a,b in zip(z,seed))
 F,_=system(z[:15],z[15:])
 delta=Q('1e-90')
 assert 10*max(map(abs,F)) < Q('.74')*delta
 low=prod(r-delta for r in z[2:15:3]);high=prod(r+delta for r in z[2:15:3])
 d=10**88;v=int(low*d)
 assert v==int(high*d) and high<lo*Q('1.0000000000001')
 assert v==4298608382978488357695792138457214531855715072192739585875485503188881031525200312733
 print('floor(maximum * 10^88) =',v)
 return z,low,high
if __name__=='__main__':
 a=Reader();a.run()
 assert max(locate(a))<Q('.0001')
 assert len(a.close)==16 and a.count==1335 and a.depth==51
 assert a.worst<Q('.00042986083855')
 for i,j in enumerate([0,4,2,3,1]):
    assert max(abs(xy(i)[u]-xy(j)[1-u]) for u in (0,1))<Q('1e-14')
    assert abs(r0[i]-r0[j])<Q('1e-14')
 sharpen(kkt())
