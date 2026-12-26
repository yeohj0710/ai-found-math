"""Exact finite-band linear programs. All scores in one positive integer unit."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm,gcd
from functools import lru_cache
import csv,json,hashlib
from pathlib import Path
OUT=Path(__file__).resolve().parent
DAYS=('2025-12-07','2026-03-01','2026-03-29')
NAMES=('A','D','G','O','X')
def datasets(day,tag,mode='primary'):
 with (OUT/'matched.csv').open(encoding='utf-8-sig') as f:
  for x in csv.DictReader(f):
   if x['day']!=day or x['sector']!=tag or x['kept']!='True':continue
   if mode=='fresh' and x['new_series']!='True':continue
   if mode!='include' and any(json.loads(x['imputed'])):continue
   x['p']=list(map(F,json.loads(x['p'])));x['y']=int(x['y'])
   yield x
@lru_cache(maxsize=16000)
def score(p,y,m,Q):
 r=int(p*Q); assert F(r,Q)==p and Q%m==0
 b=(r-y*Q)**2
 def h(j):
  a=j*(Q//m);z=a+Q//m;t=min(z,max(a,r))
  return m*((t*t-a*a) if not y else (Q-t)**2-(Q-z)**2)
 ss=[h(j) for j in range(m)]
 assert sum(ss)==b*m
 return [b]+ss
def matrix(rows,m,sym,Q=None):
 if Q is None:Q=lcm(m,*(p.denominator for x in rows for p in x['p']))
 sums=[]
 for i in range(len(rows[0]['p'])):
  b,*s=map(sum,zip(*(score(x['p'][i],x['y'],m,Q) for x in rows)))
  sums.append([2*b]+([s[j]+s[-j-1] for j in range(m//2)] if sym else [2*v for v in s]))
 return sums,2*Q*Q*len(rows)
def differences(S,L,ids):
 u=[S[i][0]-S[L][0] for i in ids]
 a=[[x-y for x,y in zip(S[L][1:],S[i][1:])] for i in ids]
 assert all(sum(row)==-v*len(row) and v>=0 for row,v in zip(a,u))
 return u,a
def reducevec(vals):
 g=gcd(*vals);return [v//g for v in vals] if g else list(vals)
def certificate(u,a,q):
 q=reducevec(q)
 assert min(q)>=0 and any(q)
 b=sum(x*y for x,y in zip(u,q))
 h=max(sum(x*y for x,y in zip(col,q)) for col in zip(*a))
 assert h>=-b
 return dict(q=q,b=b,h=h)
def bounds2(u,a):
 # Nonnegative support directions in R^2. Breakpoints and boundary rays suffice.
 if len(u)==1:return certificate(u,a,[1])
 x,y=a
 rays={(1,0),(0,1)}
 for j,l in combinations(range(len(x)),2):
  p=y[l]-y[j];q=x[j]-x[l]
  if p*q>0:rays.add((abs(p),abs(q)))
 best=None
 for p,q in sorted(rays):
  b=p*u[0]+q*u[1]
  h=max(p*v+q*w for v,w in zip(x,y))
  if h<0:return certificate(u,a,[p,q])
  if b and (best is None or h*best[0]<best[1]*b):best=(b,h,p,q)
 if best is None:return certificate(u,a,[1,0])
 return certificate(u,a,best[2:])
def game(u,a):
 # Exact simplex, Bland pivots. Positive shift makes the auxiliary LP bounded.
 n=len(u);m=len(a[0])
 assert min(u)>0
 C=1+max((-min(row))//b for b,row in zip(u,a))
 A=[[v+C*b for b,v in zip(u,col)] for col in zip(*a)]
 assert min(map(min,A))>0
 T=[[F(z) for z in row]+[F(i==j) for j in range(m)]+[F(1)] for i,row in enumerate(A)]
 T.append([F(-b) for b in u]+[F(0)]*(m+1))
 basis=[n+i for i in range(m)]
 while True:
  j=next((j for j,v in enumerate(T[-1][:-1]) if v<0),None)
  if j is None:break
  r=min((T[i][-1]/row[j],basis[i],i) for i,row in enumerate(T[:-1]) if row[j]>0)[2]
  v=T[r][j];T[r]=[x/v for x in T[r]];basis[r]=j
  for i in range(m+1):
   if i==r or not T[i][j]:continue
   v=T[i][j];T[i]=[x-v*y for x,y in zip(T[i],T[r])]
 y=[F(0)]*n
 for i,j in enumerate(basis):
  if j<n:y[j]=T[i][-1]
 z=T[-1][-1];p=[w/z for w in T[-1][n:-1]]
 denom=lcm(*(v.denominator for v in y));cert=certificate(u,a,[int(v*denom) for v in y])
 assert sum(p)==1 and min(p)>=0 and z>0
 assert F(cert['h'],cert['b'])==1/z-C==min(sum(v*r for v,r in zip(row,p))/b for row,b in zip(a,u))
 return cert,[(j,v) for j,v in enumerate(p) if v]
def support2(u,a,t):
 # Find a deterministic witness at the certified bound, fewest then leftmost bands.
 if t==0:return []
 n=t.numerator;d=t.denominator
 R=[[n*v-(d-n)*b for v in row] for b,row in zip(u,a)]
 for j,col in enumerate(zip(*R)):
  if min(col)>=0:return [(j,F(1))]
 assert len(u)==2
 for j,k in combinations(range(len(a[0])),2):
  lo=F(0);hi=F(1)
  for row in R:
   s=row[j]-row[k]
   if s>0:lo=max(lo,F(-row[k],s))
   elif s<0:hi=min(hi,F(-row[k],s))
   elif row[k]<0:hi=F(-1)
  if lo<=hi:return [(j,lo),(k,1-lo)]
 raise AssertionError('missing primal')
def margin(u,a,t,p):
 return [(1-t)*b-t*sum(v*row[j] for j,v in p) for b,row in zip(u,a)]
def solve(u,a):
 if len(u)<=2:
  cert=bounds2(u,a);p=[]
 else:
  cert,p=game(u,a)
 b,h=cert['b'],cert['h']
 if h<0:return dict(**cert,status='impossible',t=None,p=[],strict=None)
 t=F(b,b+h) if b else F(0)
 if len(u)<=2:p=support2(u,a,t)
 assert max(margin(u,a,t,p))==0
 strict=None;strict_p=p
 if t<1:
  # In all real optimized panels the leader is unique. Also handle ties for k<=2.
  if min(u)>0:strict=t+(1-t)/100
  elif len(u)<=2:
   new,pp=game([1]*len(u),a)
   if new['h']>0:
    strict_p=pp
    strict=max(F(v,v+sum(f*row[j] for j,f in pp)) for row,v in zip(a,u))
    strict+=(1-strict)/100
   else:cert['flat_q']=new['q']
 if strict is not None:assert strict<1 and max(margin(u,a,strict,strict_p))<0
 return dict(**cert,status='only1' if t==1 else 'finite',t=t,p=p,strict=strict,strict_p=strict_p)
def exp_weights(sol,m,sym,strict=False):
 t=sol['strict' if strict else 't']
 if t is None:return {}
 w={}
 for j,p in sol['strict_p' if strict else 'p']:
  w[j+1]=t*p/(2 if sym else 1)
  if sym:w[m-j]=w[j+1]
 assert sum(w.values())==t
 return dict(sorted(w.items()))
def cut(sol):return sol['t'] if sol['status']=='finite' else F(2)
def analyze(S,maxk=4):
 n=len(S);L=min(range(n),key=lambda i:S[i][0])
 ids=[i for i in range(n) if i!=L]
 by={}
 for k in range(1,min(maxk,len(ids))+1):
  for g in combinations(ids,k):
   u,a=differences(S,L,g)
   by[g]=solve(u,a)
 return L,by
def winner(by,k):
 return min((g for g in by if len(g)==k),key=lambda g:(cut(by[g]),g))
def second(by):return sorted(cut(s) for g,s in by.items() if len(g)==1)[1]
def key(g):return ''.join(NAMES[i] for i in g)
def percent(t):return 'inf' if t is None or t>1 else f'{float(100*t):.5f}'
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def save(path,x):
 s=json.dumps(x,indent=2,ensure_ascii=False,default=str,sort_keys=True)+'\n'
 if path.exists() and path.name=='lock.json':assert path.read_bytes()==s.encode()
 else:path.write_bytes(s.encode())
def write(name,rows):
 with (OUT/name).open('w',encoding='utf-8-sig',newline='') as f:
  w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def design():
 for tag in 'MS':
  for m in (20,10,40):
   for sym in (True,False):yield tag,m,sym
def label(tag,m,sym):return tag+'_'+str(m)+('_sym' if sym else '_free')
def freeze():
 assert digest(OUT/'matched.csv')=='dfa215cd8bd177d03f15f414e046764e4ec2f14be7c34d903fd4b7a089d1c83e'
 lock={}
 for tag,m,sym in design():
  rows=list(datasets(DAYS[0],tag));S,unit=matrix(rows,m,sym)
  L,by=analyze(S)
  assert min(S[i][0] for i in range(5) if i!=L)>S[L][0]
  case=label(tag,m,sym)
  lock[case]=dict(leader=L,n=len(rows),unit=unit,S=S,picks={k:key(winner(by,k)) if cut(by[winner(by,k)])<1 else None for k in range(1,5)},results={key(g):s for g,s in by.items()})
  print(case,NAMES[L],*[key(winner(by,k))+' '+percent(cut(by[winner(by,k)])) for k in range(1,5)],'second',percent(second(by)))
 save(OUT/'lock.json',lock)
 print(digest(OUT/'lock.json'))
if __name__=='__main__':freeze()
