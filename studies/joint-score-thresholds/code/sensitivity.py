from evaluate import *
def level(S):
 L,by=analyze(S,2)
 g=best(by,2);s=by[g]
 return dict(leader=NAMES[L],one=percent(cut(by[best(by,1)])),second=percent(second(by)),pair=key(g) if s['status']=='finite' else s['status'],joint=percent(cut(s)),gap=gap(second(by),cut(s)))
def minus(S,T):return [[x-y for x,y in zip(a,b)] for a,b in zip(S,T)]
def checks():
 lock=locked();rem=[];actions=[];influence=[];variants=[]
 for tag in 'MS':
  for sym in (True,False):
   case=label(tag,20,sym);rule=lock[case]
   k=2 if rule['picks']['2'] else 1
   r=fixed(rule,k)
   L,g,t,p=r
   for day in DAYS:
    rows=list(datasets(day,tag))
    Q=lcm(20,*(v.denominator for x in rows for v in x['p']))
    S,U=matrix(rows,20,sym,Q);n=len(rows)
    for mode in ['primary','include']+(['fresh'] if tag=='S' and day!=DAYS[0] else []):
     alt=list(datasets(day,tag,mode));sa,ua=matrix(alt,20,sym)
     variants.append(dict(case=case,day=day,variant=mode,n=len(alt),**level(sa)))
    buckets=defaultdict(list)
    for x in rows:buckets[x['event']].append(x)
    for ev,subset in buckets.items():
     T,V=matrix(subset,20,sym,Q)
     R=minus(S,T)
     _,d,_=applied(R,U-V,r)
     other=level(R)
     rem.append(dict(case=case,day=day,removed=ev,dropped=len(subset),n=n-len(subset),**other,original=NAMES[L],fixed_rivals=key(g),fixed_diff=asdec(d),fixed_outcome=outcome(d)))
    # Also weight each independent group equally, and omit entire sources.
    fac=lcm(*map(len,buckets.values()))
    E=[[0]*len(S[0]) for _ in S]
    for ev,subset in buckets.items():
     T,V=matrix(subset,20,sym,Q)
     for i,s in enumerate(T):
      for j,b in enumerate(s):E[i][j]+=b*(fac//len(subset))
    for source in sorted({x['source'] for x in rows})+['equal-event']:
     if source=='equal-event':R=E;v=2*Q**2*fac*len(buckets);n2=n
     else:
      sub=[x for x in rows if x['source']!=source];R,v=matrix(sub,20,sym,Q);n2=len(sub)
     _,d,_=applied(R,v,r)
     influence.append(dict(case=case,day=day,change=source,n=n2,**level(R),original=NAMES[L],fixed_rivals=key(g),fixed_diff=asdec(d),fixed_outcome=outcome(d)))
    if day!=DAYS[0]:continue
    for x in rows:
     Z,V=matrix([x],20,sym,Q)
     for i in g:
      for j,z in p:
       b=F(Z[i][0]-Z[L][0],V)
       a=F(Z[i][j+1]-Z[L][j+1],V)
       actions.append(dict(case=case,leader=NAMES[L],rival=NAMES[i],item=x['k'],event=x['event'],ref=x['ref'][:10],source=x['source'],title=x['title'],y=x['y'],p_L=x['p'][L],p_i=x['p'][i],band=j+1,group_weight=t*z,brier_delta=b,band_delta=a,mean_change=t*z*(a-b)/n))
 write('leave_event.csv',rem);write('cases.csv',actions);write('leave_source.csv',influence);write('sensitivity.csv',variants)
 summary=[]
 for case,day in sorted(set((x['case'],x['day']) for x in rem)):
  a=[x for x in rem if x['case']==case and x['day']==day]
  gf=[float(x['gap']) for x in a if x['gap'] not in ('undefined','inf')]
  th=[float(x['joint']) for x in a if x['joint']!='inf']
  summary.append(dict(case=case,day=day,n=len(a),finite=len(th),min_t=min(th,default=''),max_t=max(th,default=''),gap_positive=sum(x>0 for x in gf),max_gap=max(gf,default=''),leaders=dict(Counter(x['leader'] for x in a)),pairs=dict(Counter(x['pair'] for x in a)),fixed_status=dict(Counter(x['fixed_outcome'] for x in a))))
 write('leave_summary.csv',summary)
if __name__=='__main__':checks()
