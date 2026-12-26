"""Rerun against the one-pass local projection, before moving the packet."""
from events import *
from fractions import Fraction as F
def audit():
 c=connect()
 checks={
 'repeated_run':"select count(*) from (select day,org,model,run,slug,variant from runs group by 1,2,3,4,5,6 having count(*)>1)",
 'repeated_item_in_run':"select count(*) from (select r,k from rows group by r,k having count(*)>1)",
 'conflicting_outcomes':"select count(*) from (select k from rows group by k having min(y)<>max(y))",
 'bad_dates':"select count(*) from items where day!=substr(due,1,10) or substr(ref,1,10)<=day or substr(ref,1,10)>date(day,'+56 days')",
 'pilot_rows':"select count(*) from items where substr(day,6,5)='12-06'"
 }
 counts={k:c.execute(v).fetchone()[0] for k,v in checks.items()};assert sum(counts.values())==0
 a=frame()[0];b=frame(True)[0]
 assert set(x['k'] for x in a)==set(x['k'] for x in b if not any(x['imputed']))
 assert all(F(v)==F(1,2) for x in b for v,i in zip(x['p'],x['imputed']) if i)
 counts.update(total_flags=sum(sum(x['imputed']) for x in b),unflagged_halves=sum(F(v)==F(1,2) for x in a if x['kept'] for v in x['p']))
 panels=[getpanel(j) for j in (0,1)]
 anchors={};exclusions=[];summaries=[]
 for p in panels:
  for day,rs in zip((p['D'],p['V1'],p['V2']),json.loads(p['rids'])):
   meta=resolve(day);anchors[day]=meta['anchor']
   rr,stats=matched(c,day,rs); include,_=matched(c,day,rs,True)
   good={x['k'] for x in rr}; pool=common(c,rs)
   assert len(pool)==sum(stats[s+'_common'] for s in 'MS')
   for k in sorted(set(pool)-good):
    x=dict(c.execute('select * from items where k=?',(k,)).fetchone())
    hist=[z for z in meta['res'] if z['source']==x['source'] and pack(z['id'])==x['id'] and z['resolution_date']==x['ref'][:10] and pack(z['direction'] or [])==x['direction']]
    reason='date_or_record' if len(hist)!=1 else 'not_confirmed_or_changed'
    assert len(hist)!=1 or hist[0]['resolved'] is not True or hist[0]['resolved_to']!=pool[k][0][0]
    exclusions.append(dict(**x,why=reason))
   for tag in 'MS':
    summaries.append(dict(panel=p['D'],day=day,tag=tag,matched=stats[tag+'_common'],date_or_record=stats[tag+'_missing_history'],unstable=stats[tag+'_unstable'],verified=stats[tag+'_verified'],flagged_extra=sum(x['sector']==tag and any(x['imputed']) for x in include)))
 for idx in (1,2):
  day=panels[1]['V'+str(idx)];f=ETC/'refs'/('release-'+day+'.json')
  if f.exists():
   j=json.loads(f.read_bytes());z=j[-1];assert len(j)==1
   assert anchors[panels[1]['D']]['timestamp']<min(x['freeze'] for x in a if x['day']==day)<z['commit']['committer']['date']
   anchors[day]['first_publication']={'commit':z['sha'],'at':z['commit']['committer']['date']}
  elif (OUT/'sources.json').exists():
   anchors[day]['first_publication']=json.loads((OUT/'sources.json').read_bytes())['anchors'][day]['first_publication']
 table('exclusions.csv',exclusions);table('history.csv',summaries)
 dump(OUT/'sources.json',dict(anchors=anchors,checks=counts))
 print(counts)
if __name__=='__main__':audit()
