from solver import *
from collections import Counter,defaultdict
LOCK='595b7623bb1be5083586f3e2b472c254a971d1fff507df27ad1f00f5b07fa138'
def locked():
 assert digest(OUT/'lock.json')==LOCK
 return json.loads((OUT/'lock.json').read_bytes())
def ids(s):return tuple(NAMES.index(i) for i in s)
def fixed(rule,k,strict=False):
 pick=rule['picks'][str(k)]
 if not pick:return None
 sol=rule['results'][pick]
 t=F(sol['strict' if strict else 't'])
 p=[(j,F(w)) for j,w in sol['strict_p' if strict else 'p']]
 return rule['leader'],ids(pick),t,p
def applied(S,U,r):
 L,g,t,p=r
 adj=[((1-t)*s[0]+t*sum(f*s[1+j] for j,f in p))/U for s in S]
 delta=[adj[i]-adj[L] for i in g]
 return [F(S[i][0]-S[L][0],U) for i in g],delta,adj
def outcome(d):
 return 'strict' if max(d)<0 else 'weak' if max(d)==0 else 'partial' if min(d)<=0 else 'none'
def asdec(ds):return '|'.join(f'{float(x):.10f}' for x in ds)
def fixedrow(case,day,kind,k,n,S,U,r):
 L,g,t,p=r;b,d,sc=applied(S,U,r)
 return dict(case=case,day=day,variant=kind,k=k,n=n,L=NAMES[L],target=key(g),lam=t,brier_diff=asdec(b),fixed_diff=asdec(d),exact_fixed_diff='|'.join(map(str,d)),scores_ADGOX=asdec(sc),status=outcome(d),n_pass=sum(x<=0 for x in d),n_strict=sum(x<0 for x in d))
def validate():
 lock=locked();items=[];counts=[]
 for tag,m,sym in design():
  case=label(tag,m,sym);rule=lock[case]
  for day in DAYS:
   modes=['primary']
   if m==20:
    modes+=['include']
    if day!=DAYS[0]:modes+=['fresh','new_vs_both'] if tag=='S' else ['new_vs_both']
   for md in modes:
    rows=list(datasets(day,tag,'fresh' if md=='new_vs_both' else md))
    if md=='new_vs_both' and day==DAYS[2]:
     prev={x['group'] for x in datasets(DAYS[1],tag)}
     rows=[x for x in rows if x['group'] not in prev]
    S,U=matrix(rows,m,sym)
    if md=='primary' and day==DAYS[0]:assert rule['S']==S and rule['unit']==U
    for k in range(1,5):
     for strict in (False,True):
      r=fixed(rule,k,strict)
      if r is None:continue
      row=fixedrow(case,day,md+('_strict' if strict else ''),k,len(rows),S,U,r)
      items.append(row)
      if md=='primary' and not strict and m==20 and k<=2:print(case,day,k,row['target'],row['fixed_diff'],row['status'])
    if m==20 and sym:
     counts.append(dict(tag=tag,day=day,variant=md,n=len(rows),events=len({x['event'] for x in rows}),yes=sum(x['y'] for x in rows),imputed=sum(any(json.loads(x['imputed'])) for x in rows),brier_ADGOX=asdec([F(s[0],U) for s in S]),sources=json.dumps(dict(Counter(x['source'] for x in rows)))))
 write('fixed.csv',items);write('coverage.csv',counts)
def best(by,k):
 cand=[g for g in by if len(g)==k]
 return min(cand,key=lambda g:(by[g]['t'] if by[g]['t'] is not None else 2,g))
def gap(a,b):
 if a>1 and b>1:return 'undefined'
 if b>1:return 'inf'
 assert b>=a
 return percent(b-a)
def full():
 lock=locked();res=[];sums=[];bandtable=[]
 for tag,m,sym in design():
  for day in DAYS:
   case=label(tag,m,sym)
   rows=list(datasets(day,tag))
   S,U=matrix(rows,m,sym)
   L,by=analyze(S)
   assert all(S[i][0]>S[L][0] for i in range(5) if i!=L)
   if day==DAYS[0]:
    assert lock[case]['leader']==L
    assert json.loads(json.dumps({key(g):s for g,s in by.items()},default=str))==lock[case]['results']
   out=dict(case=case,day=day,n=len(rows),L=NAMES[L],brier_ADGOX=asdec([F(s[0],U) for s in S]),second_pct=percent(second(by)),gap_pp=gap(second(by),cut(by[best(by,2)])))
   for k in range(1,5):
    g=best(by,k);ss=by[g]
    out['k'+str(k)]=key(g) if ss['status']=='finite' else ss['status']
    out['pct'+str(k)]=percent(cut(ss))
   sums.append(out)
   for g,s in by.items():
    w=exp_weights(s,m,sym);v=exp_weights(s,m,sym,True)
    res.append(dict(case=case,day=day,L=NAMES[L],rivals=key(g),status=s['status'],threshold=percent(cut(s)),closed=s['t'],q='|'.join(map(str,s['q'])),B_q=F(s['b'],U),H_q=F(s['h'],U),weights=json.dumps(w,default=str),strict_at=s['strict'],strict_weights=json.dumps(v,default=str)))
   for i,row in enumerate(S):
    for j,b in enumerate(row[1:]):
     bandtable.append(dict(case=case,day=day,model=NAMES[i],band=j+1,loss=F(b,U),diff_from_leader=F(b-S[L][1+j],U)))
 write('thresholds.csv',sums);write('certificates.csv',res);write('bands.csv',bandtable)
if __name__=='__main__':validate();full()
