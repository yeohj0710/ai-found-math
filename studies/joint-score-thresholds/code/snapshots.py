"""Retrieve only public question and historical resolution metadata."""
from panels import *
import requests
P=ETC/'meta';P.mkdir(exist_ok=True)
repo='forecastingresearch/forecastbench-datasets'
http=requests.Session()
def get(url):
 r=http.get(url,timeout=(10,25));r.raise_for_status()
 return r.content
def resolve(day):
 file=P/(day+'.json')
 if file.exists():return json.loads(file.read_bytes())
 t=move(day,70)+'T00:00:00Z'
 url=f'https://api.github.com/repos/{repo}/commits?until={t}&per_page=1'
 ref=OUT/'sources.json'
 pinned=json.loads(ref.read_bytes())['anchors'][day] if ref.exists() else None
 if pinned:
  sha=pinned['sha'];at=pinned['timestamp']
 else:
  a=json.loads(get(url))[0]
  sha=a['sha'];at=a['commit']['committer']['date']
 assert at<=t
 anchor=dict(sha=sha,timestamp=at,cutoff=t,query=url)
 result={'anchor':anchor}
 for kind,leaf in [('res',f'resolution_sets/{day}_resolution_set.json'),('questions',f'question_sets/{day}-llm.json')]:
  link=f'https://raw.githubusercontent.com/{repo}/{sha}/datasets/'+leaf
  b=get(link)
  anchor[kind]=dict(link=link,sha256=hashlib.sha256(b).hexdigest())
  if pinned:assert anchor[kind]==pinned[kind]
  j=json.loads(b)
  assert j['forecast_due_date'][:10]==day
  cols=('id','source','direction','resolution_date','resolved_to','resolved') if kind=='res' else ('id','source','question','question_text','url','resolution_dates','direction','freeze_datetime','freeze_date','background','resolution_criteria')
  rows=j['resolutions' if kind=='res' else kind]
  print(day,kind,len(rows),list(j),list(rows[0]),flush=True)
  result[kind]=[{k:v for k,v in r.items() if k in cols and (kind=='res' or k not in ('background','resolution_criteria'))} for r in rows if type(r['id']) in [str,int]]
  if kind=='questions':
   result['details']={k:v for k,v in j.items() if k!='questions' and len(str(v))<200}
 dump(file,result);return result
if __name__=='__main__':
 for d in sys.argv[1:]: resolve(d)
