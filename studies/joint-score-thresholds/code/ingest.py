"""Single pass over the pinned compressed release. No raw archive on disk."""
from pathlib import Path
from datetime import date,timedelta
from collections import Counter
import json,sys,sqlite3,hashlib,tarfile,gzip,requests,os
from decimal import Decimal
OUT=Path(__file__).resolve().parent
ETC=OUT.parent/'etc'
URL='https://www.forecastbench.org/assets/data/processed-forecast-sets/processed_forecast_sets.tar.gz'
ETAG='b21150d583fb0e43e9ced9ff1fdf34f8'
GEN='1798188006635388'
SIZE=95185048
def pack(x):return json.dumps(x,ensure_ascii=False,separators=(',',':'),sort_keys=True)
def dump(p,x):p.write_text(json.dumps(x,ensure_ascii=False,indent=2,sort_keys=True)+'\n',encoding='utf8')
class Stream:
 def __init__(self,raw):
  self.raw=raw;self.n=0;self.sha=hashlib.sha256();self.md5=hashlib.md5()
 def read(self,n):
  b=self.raw.read(n)
  self.n+=len(b);self.sha.update(b);self.md5.update(b)
  return b
def valid(v):return type(v) in (int,Decimal) and 0<=v<=1
def ingest(src):
 db=ETC/'projection.sqlite'
 if db.exists():raise SystemExit('Projection exists. Reuse it.')
 c=sqlite3.connect(db)
 c.executescript('''pragma cache_size=-8192;
 create table runs(r integer primary key,day,org,model,run,slug,variant,question,file,sha,n,counts);
 create table rows(r integer,k integer,y integer,p text,i integer);
 create table items(k integer primary key,day,source,id,due,ref,direction);
 create index by_run on rows(r);''')
 keys={};h=Counter();schemas=Counter()
 dmax=(date(2026,12,25)-timedelta(56)).isoformat()
 with gzip.GzipFile(fileobj=src,mode='rb') as gz,tarfile.open(fileobj=gz,mode='r|',bufsize=128*1024) as tf:
  for m in tf:
   if not m.isfile():continue
   h['files']+=1
   d=m.name.split('/')[-2]
   if d<'2025-01-01' or d>dmax or d[5:]=='12-06':
    h['date_excluded']+=1;continue
   b=tf.extractfile(m).read()
   j=json.loads(b,parse_float=Decimal)
   schemas[','.join(sorted(j))]+=1
   if j.get('organization')!='ForecastBench' or j.get('leaderboard_eligible') is not True or 'llm' not in j.get('question_set','').lower():
    h['not_official_llm']+=1;continue
   if d!=j['forecast_due_date'][:10]:h['bad_file_day']+=1;continue
   e=(date.fromisoformat(d)+timedelta(56)).isoformat()
   fields=[str(j.get(k) or '') for k in ('model_organization','model','model_run_key','model_run_slug','forecast_variant_key','question_set')]
   r=c.execute('insert into runs values(NULL,?,?,?,?,?,?,?,?,?,?,?)',(d,*fields,m.name,hashlib.sha256(b).hexdigest(),len(j['forecasts']),None)).lastrowid
   counts=Counter();rows=[]
   for f in j['forecasts']:
    due=f.get('forecast_due_date') or '';rd=f.get('resolution_date') or ''
    if not isinstance(f.get('id'),(int,str)) or not isinstance(f.get('source'),str):counts['compound']+=1;continue
    if due[:10]!=d:counts['mismatch']+=1;continue
    if not d<rd[:10]<=e:counts['outside']+=1;continue
    if f.get('resolved') is not True:counts['unresolved']+=1;continue
    y=f.get('resolved_to');p=f.get('forecast')
    if not valid(y) or y not in [0,1]:counts['nonbinary']+=1;continue
    if not valid(p) or type(f.get('imputed'))!=bool:counts['invalid']+=1;continue
    key=d,f['source'],pack(f['id']),due,rd,pack(f.get('direction'))
    if key not in keys:
     keys[key]=c.execute('insert into items values(NULL,?,?,?,?,?,?)',key).lastrowid
    rows.append((r,keys[key],int(y),str(p),int(f['imputed'])))
    counts['imputed' if f['imputed'] else 'real']+=1
   c.executemany('insert into rows values(?,?,?,?,?)',rows)
   c.execute('update runs set counts=? where r=?',(pack(counts),r))
   h.update(counts);h['runs']+=1
  while gz.read(1<<20):pass
 while src.read(1<<20):pass
 assert src.n==SIZE and src.md5.hexdigest()==ETAG
 info=dict(url=URL,generation=GEN,bytes=src.n,md5=ETAG,sha256=src.sha.hexdigest(),counts=h,schemas=schemas)
 path=OUT/'release.json'
 if path.exists():assert info==json.loads(path.read_bytes())
 else:dump(path,info)
 c.commit();c.close()
 print(info['sha256'],h)
if __name__=='__main__':
 ETC.mkdir(exist_ok=True)
 if (ETC/'projection.sqlite').exists():sys.exit('Projection exists. Reuse it.')
 if len(sys.argv)>1:
  with open(sys.argv[1],'rb') as f:ingest(Stream(f))
 else:
  with requests.get(URL,headers={'If-Match':'"'+ETAG+'"','Accept-Encoding':'identity'},stream=True,timeout=(12,50)) as resp:
   resp.raise_for_status()
   assert resp.status_code==200 and resp.headers['x-goog-generation']==GEN and int(resp.headers['Content-Length'])==SIZE, 'release changed'
   ingest(Stream(resp.raw))
