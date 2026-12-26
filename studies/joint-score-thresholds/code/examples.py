"""Rational binary constructions and exhaustive vertex checks."""
from solver import *
from itertools import product
def realize(A):
 k=len(A);d=len(A[0]);m=2*d
 e=F(1,4*m*(1+max(abs(x) for row in A for x in row)))
 rows=[]
 for i in range(k):
  for j in range(d):
   c=F(2*j+1,2*m)
   z=e*A[i][j]/(2*m*c)
   assert abs(z)<F(1,2*m)
   p=[c+z]*(k+1);p[i+1]=c-z
   y=(i+j)%2
   if y:p=[1-v for v in p]
   rows.append(dict(y=y,p=p))
 S,U=matrix(rows,m,True)
 for i in range(k):
  assert [F(x-y,U) for x,y in zip(S[0][1:],S[i+1][1:])]==[e*v/len(rows) for v in A[i]]
 return rows,S
def construct(k,d,r,h):
 v=r/(1-r)
 a=[[(k*h-k+1 if i==j else F(1)) if j<k else -(d*v+k*h)/(d-k) for j in range(d)] for i in range(k)]
 return realize(a)
def vertices(u,a):
 # Exhaust all nonzero basic solutions of the covering form, independently.
 if not any(u):return F(0)
 m=len(a[0]);g=[[F(x+b) for x in row] for b,row in zip(u,a)]
 found=[]
 for j in range(m):
  for i in range(len(u)):
   if g[i][j]<=0:continue
   t=u[i]/g[i][j]
   if 0<=t<=1 and all(row[j]*t>=b for b,row in zip(u,g)):found.append(t)
 if len(u)==2:
  for j,l in combinations(range(m),2):
   a0,b0=g[0][j],g[0][l];a1,b1=g[1][j],g[1][l]
   det=a0*b1-b0*a1
   if not det:continue
   s=(b1*u[0]-b0*u[1])/det;t=(a0*u[1]-a1*u[0])/det
   if s>=0 and t>=0 and s+t<=1:found.append(s+t)
 return min(found,default=None)
def examples():
 tests=[];n=0
 for k,d in [(2,3),(2,10),(3,10),(4,10)]:
  for r in [F(1,3),F(1,100)]:
   v=r/(1-r)
   for h in [F(1),F(1,4),F(1,10000),F(0),-v/2]:
    rows,S=construct(k,d,r,h)
    L,by=analyze(S);assert L==0
    for group,x in by.items():
     want=r if len(group)<k else (v/(v+h) if h>=0 else None)
     assert x['t']==want
     if len(group)<=2:assert vertices(*differences(S,L,group))==want
     if len(group)==k and 0<h<1:assert sorted(x['p'])==[(i,F(1,k)) for i in range(k)]
     n+=1
    if d==3 and r==F(1,3):tests.append(dict(k=k,m=2*d,r=r,h=h,questions=rows,all_t=want))
 save(OUT/'toy.json',tests)
 # Every row pair with three columns in this integer box and negative mean.
 vec=[r for r in product(range(-2,3),repeat=3) if sum(r)<0]
 cases=0
 for x,y in product(vec,repeat=2):
  a=[[3*v for v in r] for r in (x,y)];u=[-sum(x),-sum(y)]
  s=solve(u,a)
  assert s['t']==vertices(u,a)
  cert,_=game(u,a)
  h,b=cert['h'],cert['b']
  assert s['t']==(F(b,b+h) if h>=0 else None)
  cases+=1
 # Baseline ties, boundary and no-displacement examples.
 assert solve([0,0],[[0,0],[0,0]])['strict'] is None
 assert solve([0,0],[[1,-1],[-1,1]])['strict'] is None
 assert solve([0,0],[[1,-1],[1,-1]])['strict'] is not None
 assert solve([0,1],[[0,0],[1,-3]])['strict'] is None
 assert solve([1,1],[[1,-1,-3],[-1,1,-3]])['t']==1
 print('Constructed subset checks:',n,'Exhaustive pairs:',cases,'Tie/edge tests: 5')
if __name__=='__main__':examples()
