from panels import *
from collections import defaultdict
from snapshots import resolve
def matched(c,day,rr,include=False):
 meta=resolve(day)
 q=defaultdict(list);history=defaultdict(list)
 for row in meta['questions']:q[row['source'],pack(row['id'])].append(row)
 for row in meta['res']:
  history[row['source'],pack(row['id']),row['resolution_date'],pack(row['direction'] or [])].append(row)
 items={x['k']:dict(x) for x in c.execute('select * from items where day=?',(day,))}
 counts=Counter();groups=[]
 cc=common(c,rr,include)
 for k,vector in cc.items():
  a=items[k];s=a['source'];key=s,a['id'];y=vector[0][0]
  label=sector(s);counts[label+'_common']+=1
  hist=history[*key,a['ref'][:10],a['direction']]
  if len(hist)!=1:counts[label+'_missing_history']+=1;continue
  h=hist[0]
  if h['resolved'] is not True or h['resolved_to']!=y:counts[label+'_unstable']+=1;continue
  if len(q[key])!=1:counts[label+'_ambiguous']+=1;continue
  z=q[key][0]
  if z['resolution_dates']!='N/A' and a['ref'][:10] not in z['resolution_dates']:counts[label+'_unexpected_date']+=1;continue
  assert a['due'][:10]==day and a['direction']=='[]' and z['freeze_datetime'][:10]<day
  groups.append(dict(**a,sector=label,title=' '.join(z['question'].split()),url=z.get('url'),freeze=z['freeze_datetime'],y=y,p=[b[1] for b in vector],imputed=[b[2] for b in vector]))
  counts[label+'_verified']+=1
 return sorted(groups,key=lambda x:(x['source'],x['title'],x['ref'],x['id'])),counts
def getpanel(i=0):
 with (OUT/'panels.csv').open(encoding='utf-8-sig') as f:return list(csv.DictReader(f))[i]
def process(i=0,include=False):
 panel=getpanel(i);rr=json.loads(panel['rids']);c=connect()
 return [matched(c,panel[label],runs,include) for label,runs in zip(['D','V1','V2'],rr)]
if __name__=='__main__':
 for rows,counts in process(int(sys.argv[1]) if len(sys.argv)>1 else 0):
  print(rows[0]['day'],counts)
  for tag in ['S','M']:
   path=ETC/(rows[0]['day']+tag+'.txt')
   with path.open('w',encoding='utf8') as f:
    for x in rows:
     if x['sector']==tag:print(x['k'],x['source'][:3],x['ref'][:10],x['title'],file=f)
