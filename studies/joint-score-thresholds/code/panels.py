"""Choose by availability alone. Do not compute scores here."""
from ingest import *
import csv
MK={'metaculus','manifold','polymarket','infer','kalshi'}
ST={'wikipedia','yfinance','fred','acled','dbnomics','serpapi'}
def sector(s):
 assert s in MK|ST,s
 return 'M' if s in MK else 'S'
def move(d,i):return str(date.fromisoformat(d)+timedelta(i))
def table(name,rows):
 with (OUT/name).open('w',encoding='utf-8-sig',newline='') as f:
  w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def connect():
 c=sqlite3.connect(ETC/'projection.sqlite')
 c.row_factory=sqlite3.Row
 return c
def clean(c,r,imputed=False):
 v={};bad=set()
 for k,y,p,i in c.execute('select k,y,p,i from rows where r=?',(r,)):
  value=(y,p,i)
  if k in v and v[k]!=value:bad.add(k)
  v[k]=value
 return {k:a for k,a in v.items() if k not in bad and (imputed or not a[2])}
def common(c,rr,imputed=False):
 ds=[clean(c,r,imputed) for r in rr]
 return {k:[d[k] for d in ds] for k in sorted(set.intersection(*(set(d) for d in ds))) if len({d[k][0] for d in ds})==1}
def identity(m):
 org={'Google DeepMind':'Google','Moonshot AI':'Moonshot','Minimax':'MiniMax','Qwen':'Alibaba'}.get(m['org'],m['org'])
 if not org or org=='ForecastBench' or 'ensemble' in m['model'].lower():return
 base=Path(m['file']).name[11:]
 if not m['run'] and not any(x in base.lower().replace('-','_') for x in ('zero_shot','scratchpad')):return
 return (org,m['model'],m['run'],m['slug'],m['variant'],base if not m['run'] else '')
def candidates(c):
 from collections import defaultdict
 runs=defaultdict(lambda:defaultdict(list))
 n={};roster=[]
 for row in c.execute('select * from runs order by day,file'):
  m=dict(row);key=identity(m)
  if not key:continue
  r=m['r'];runs[m['day']][key].append(r)
  n[r]=len(clean(c,r))
  roster.append(dict(**m,valid_unique=n[r],parent=key[0]))
 table('eligible.csv',roster)
 labels={k:sector(s) for k,s in c.execute('select k,source from items')}
 panels=[]
 for day in sorted(runs):
  days=[move(day,i) for i in [0,84,112]]
  if not all(d in runs for d in days):continue
  choices=[]
  for k in set.intersection(*(set(runs[d]) for d in days)):
   if any(len(runs[d][k])!=1 for d in days):continue
   rs=[runs[d][k][0] for d in days]
   choices.append((-min(n[r] for r in rs),k,rs))
  devs={}
  for _,k,rs in sorted(choices):devs.setdefault(k[0],rs)
  models=sorted(list(devs)[:5])
  info=dict(D=day,V1=days[1],V2=days[2],available=len(devs),orgs='|'.join(models),n=len(models))
  cc=[]
  if models:
   for rs in zip(*(devs[k] for k in models)):
    cc.append(Counter(labels[k] for k in common(c,rs)))
  for tag in ['M','S']:info[tag]='|'.join(str(x[tag]) for x in cc)
  info['prepass']=sum(bool(cc) and min(x[tag] for x in cc)>=30 and len(models)>=3 for tag in ['M','S'])
  info['rids']=pack(list(zip(*(devs[k] for k in models))))
  panels.append(info)
 panels.sort(key=lambda j:(-j['prepass'],-j['n'],j['D']))
 table('panels.csv',panels)
 return panels
if __name__=='__main__':
 for i in candidates(connect()):print(i['D'],i['n'],i['orgs'],i['M'],i['S'],i['prepass'])
