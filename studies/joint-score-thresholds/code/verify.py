"""Independent certificate verifier. No LP solver needed. Standard Python only."""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from collections import Counter,defaultdict
import csv,json,hashlib
P=Path(__file__).resolve().parent
def read(n):
 with (P/(n+'.csv')).open(encoding='utf-8-sig') as f:return list(csv.DictReader(f))
def sha(n):return hashlib.sha256((P/n).read_bytes()).hexdigest()
@lru_cache(None)
def increments(p,y,m):
 # Integral in error coordinates, by differencing the antiderivative at grid points.
 f=[min(F(j,m),abs(p-y))**2 for j in range(m+1)]
 z=[(b-a)*m for a,b in zip(f,f[1:])]
 if y==1:z.reverse()
 assert sum(z)==m*(p-y)**2
 return z
def weights(r,strict=False):
 return {int(i)-1:F(x) for i,x in json.loads(r['strict_weights' if strict else 'weights']).items()}
def adj(b,v,w):
 return (1-sum(w.values()))*b+sum(x*v[j] for j,x in w.items())
def verify():
 assert sha('plan.md')=='cf107c785f1bf3e4240786fed20975e41edb12406a2061b73e988680f49807a3'
 assert sha('lock.json')=='595b7623bb1be5083586f3e2b472c254a971d1fff507df27ad1f00f5b07fa138'
 assert sha('matched.csv')=='dfa215cd8bd177d03f15f414e046764e4ec2f14be7c34d903fd4b7a089d1c83e'
 data=defaultdict(list);seen=set()
 for r in read('matched'):
  if r['kept']!='True' or any(json.loads(r['imputed'])):continue
  u=tuple(r[k] for k in 'source id due ref direction'.split())
  assert u not in seen and r['day']==r['due'][:10] and r['y'] in ('0','1')
  seen.add(u)
  ps=list(map(F,json.loads(r['p'])))
  assert len(ps)==5 and 0<=min(ps)<=max(ps)<=1
  data[r['sector'],r['day']].append((r['event'],ps,int(r['y'])))
 days=sorted(set(d for s,d in data))
 assert len(days)==3
 for s in 'SM':
  first={x[0] for x in data[s,days[0]]}
  assert not any(x[0] in first for d in days[1:] for x in data[s,d])
 scores={};names='ADGOX'
 for (s,d),rr in data.items():
  for m in (10,20,40):
   for i,a in enumerate(names):
    n=len(rr)
    b=sum((p[i]-y)**2 for _,p,y in rr)/n
    vals=[sum(col)/n for col in zip(*(increments(p[i],y,m) for _,p,y in rr))]
    assert b==sum(vals)/m
    scores[s,m,d,a]=(b,vals)
 certs=read('certificates');by=defaultdict(dict)
 for r in certs:
  c=r['case'];d=r['day'];L=r['L'];g=r['rivals'];s,m,sym=c.split('_');m=int(m)
  b,v=scores[s,m,d,L]
  assert all(scores[s,m,d,i][0]>b for i in names if i!=L)
  assert L not in g and g not in by[c,d]
  q=list(map(int,r['q'].split('|')))
  assert len(q)==len(g) and min(q)>=0 and sum(q)>0
  base=sum(w*(scores[s,m,d,i][0]-b) for w,i in zip(q,g))
  a=[sum(w*(v[j]-scores[s,m,d,i][1][j]) for w,i in zip(q,g)) for j in range(m)]
  H=max((x+y)/2 for x,y in zip(a,a[::-1])) if sym=='sym' else max(a)
  assert base==F(r['B_q'])>0 and H==F(r['H_q'])
  status=r['status']
  expected='impossible' if H<0 else 'only1' if H==0 else 'finite'
  assert status==expected
  if H>=0:
   t=base/(base+H)
   assert t==F(r['closed'])
   for strict in (False,True):
    if strict and H==0:continue
    w=weights(r,strict)
    assert all(0<=j<m and u>0 for j,u in w.items())
    if sym=='sym':assert all(w[m-j-1]==u for j,u in w.items())
    if strict:assert t<sum(w.values())==F(r['strict_at'])<1
    else:assert t==sum(w.values())
    worst=max(adj(*scores[s,m,d,i],w)-adj(b,v,w) for i in g)
    if strict:assert worst<0
    else:assert worst==0
  else:assert not r['closed'] and not weights(r)
  by[c,d][g]=r
 assert len(by)==36 and len(certs)==540
 lock=json.loads((P/'lock.json').read_bytes())
 tmap={}
 for r in read('thresholds'):
  c,d,L=r['case'],r['day'],r['L']
  z=by[c,d]
  def T(g):return F(z[g]['closed']) if z[g]['status']=='finite' else F(2)
  def pct(t):return f'{float(t*100):.5f}' if t<1 else 'inf'
  for k in range(1,5):
   groups=[''.join(x) for x in combinations(names.replace(L,''),k)]
   assert set(groups)=={g for g in z if len(g)==k}
   g=min(groups,key=lambda g:(T(g),g))
   assert pct(T(g))==r['pct'+str(k)]
   if T(g)<1:assert g==r['k'+str(k)]
   if d==days[0]:assert lock[c]['picks'][str(k)]==(g if T(g)<1 else None)
   tmap[c,d,k]=T(g)
  sec=sorted(T(i) for i in z if len(i)==1)[1]
  assert pct(sec)==r['second_pct'] and tmap[c,d,2]>=sec
  a=tmap[c,d,2]
  assert r['gap_pp']==('undefined' if sec==2 else 'inf' if a==2 else pct(a-sec))
 for c,d,k in tmap:
  s,m,mode=c.split('_')
  if m!='10':assert tmap[c,d,k]<=tmap[s+'_'+str(int(m)//2)+'_'+mode,d,k]
  if mode=='free':assert tmap[c,d,k]<=tmap[s+'_'+m+'_sym',d,k]
  if k>1:assert tmap[c,d,k]>=tmap[c,d,k-1]
 nfix=0
 for r in read('fixed'):
  if r['variant'] not in ('primary','primary_strict'):continue
  c,d,L,g=r['case'],r['day'],r['L'],r['target'];s,m,mode=c.split('_');m=int(m)
  cert=by[c,days[0]][g]
  assert L==cert['L'] and lock[c]['picks'][r['k']]==g
  strict=r['variant'].endswith('strict')
  w=weights(cert,strict)
  assert sum(w.values())==F(r['lam'])
  sol=lock[c]['results'][g]
  p=[(j,F(v)) for j,v in sol['strict_p' if strict else 'p']]
  assert sum(w.values())==F(sol['strict' if strict else 't'])
  for j,v in p:assert w[j]*(2 if mode=='sym' else 1)==v*F(r['lam'])
  diff=[adj(*scores[s,m,d,i],w)-adj(*scores[s,m,d,L],w) for i in g]
  assert diff==list(map(F,r['exact_fixed_diff'].split('|')))
  assert sum(x<=0 for x in diff)==int(r['n_pass'])
  nfix+=1
 print('PASS',len(seen),'items,',len(certs),'certificates',dict(Counter(x['status'] for x in certs)),nfix,'fixed evaluations')
if __name__=='__main__':verify()
