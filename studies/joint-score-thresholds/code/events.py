"""Event adjudication based on wording, without scores or outcome direction.
Numbers are stable item keys assigned by the release's stream order."""
from match import *
import re,unicodedata
families={
 'Ukraine-conflict':[13222,13223,13261,13263,13269,10100,10115,10139,8942],
 'Thai-Cambodia':[13225,13257], 'EU-Russia-gas':[13224,13226],
 'US-AI-controls':[13220,13221,13251,13252,10116,8914],
 'Bitcoin-price':[13238,10091,8908,8964],
 'ETH-price':[13291,8947,8963], 'SOL-price':[13272,8972],
 'Venezuela':[13241,10117,8902,8917,8931],
 'OpenAI-governance':[13246,13254], 'US-CPI':[13268,10085],
 'Iran-conflict':[13228,13242,13236,13282,13300,13277,10122,10140,10137,8907,8933,8940,8938,8941,8988,8977,8966,8958,8969,8985,8967,8950],
 'Israel-Gaza':[13253,13298,10131],
 'pandemic':[13270,13281], 'Oscars98':[13266,13279,13285,13290,10094,10106,10086,10121,10138,10155,10126,10124,10149,10156,10154],
 'AI-rank':[13289,13286,13262,13280,13278,13284,13273,8961],
 'box-office-2025':[13235,13260,13275,10157],
 'US-Fed-rate':[13274,10132,8987],
 'NATO-exit':[13267,8909],
 'Sudan':[10079,8897,8899], 'FDA-LLM':[10080,8898], 'Arctic-March':[10082,8901],
 'Claude5':[10087,8957], 'US-recession-2025':[10089,10098],
 'OpenAI-IPO':[10095,10114], 'Hungary-2026':[10096,10107,8910,8913,8925,8924,8949,8962],
 'X-UK':[10092,8906], 'Israel-penal':[10112,8929], 'Cybertruck':[10108,8927],
 'House-reprimand':[10109,8928], 'NCAA-2026':[10150,10133,8918,8904],
 'NBA-25-26':[10153,10147,10142,10128,10134,10152,10141,10148,10130,10144,10145,10135,8952,8954,8973,8955,8946,8984,8974,8991,8960,8986,8956,8951,8970],
 'LaLiga-25-26':[10084,8905], 'Powell':[8911,8926,8922],
 'Eurovision':[8923,8979,8968], 'oil-price':[8992,8981,8945], 'NHL-25-26':[8976,8975,8965],
 'ICE-shooting':[10105,10143], 'tariffs':[10104,8978],
 'democracy-index-2025':[8919,8921,8920],
 'first-AI-rank':[13851,13850,13865,13836,13852,13839,13838,10652,10651,10654,10661,10650,10657,10670],
 'first-US-recession':[13799,10645],
 'first-Iran':[13798,13821,13866,13842,13841,10644,10669,10655,10658]
}
bykey={k:name for name,ks in families.items() for k in ks}
assert len(bykey)==sum(map(len,families.values()))
def simple(t):
 return re.sub('[^a-z0-9]','',unicodedata.normalize('NFKD',t.lower()))
def cluster(x):
 s=x['source'];t=x['title'];i=json.loads(x['id'])
 if s in MK:return 'M/'+bykey.get(x['k'],s+'/'+str(i))
 if s=='acled':
  i=re.search(' in (.+?) for the 30 days',t)[1]
 if s=='wikipedia':
  if 'world record' in t:i=t.split('world record for ')[-1].split(' on {')[0]
  elif 'vaccine' in t:i=t.split('developed for ')[-1].split(' by {')[0].split(' in {')[0]
  elif 'Elo rating' in t or 'FIDE ranking' in t:i=t.split('will ')[1].split(' have ')[0]
  else:raise ValueError(t)
 if s=='fred':
  if i in ['DFF','EFFR','DFEDTARU','DFEDTARL','IORB','OBFR']:i='FedRate'
  if i in ['DGS10','WGS10YR']:i='US10Y'
  if i.startswith('BAML'):i=re.sub('(?:OAS|EY)$','',i)
  if i.startswith('SOFR'):i='SOFR'
 # Post-lock spelling and broad-family audit. The discovery rows do not change.
 alias={'gukeshd':'gukeshdommaraju','akrotirianddekhelia':'akrotirianddhekelia',
        'toxocariasisocularlarvamigransolm':'toxocariasis',
        'toxocariasisviscerallarvamigransvlm':'toxocariasis'}
 return 'S/'+s+'/'+alias.get(simple(i),simple(i))
def frame(include=False,first=False):
 panel=getpanel(1);runs=json.loads(panel['rids']);c=connect()
 initial=process(0,False)
 training={cluster(x) for x in initial[0][0] if x['sector']=='M'}
 upper=[x for x in initial[1][0] if x['sector']=='M' and cluster(x) not in training]
 assert len(upper)<30
 log={'first_V1_market_upper':len(upper),'days':{},'runs':[]}
 disc=set();raw=set();sets=[]
 for idx,(rows,counts) in enumerate(process(1,include)):
  d=rows[0]['day']
  meta=resolve(d);log['runs'].append([dict(c.execute('select * from runs where r=?',(r,)).fetchone()) for r in runs[idx]])
  if idx==0:anchor=meta['anchor']['timestamp']
  else:assert anchor<min(x['freeze'] for x in rows)
  audit=dict(d=d,history=meta['anchor'],freeze=min(x['freeze'] for x in rows),checks=counts)
  log['days'][d]=audit
  for tag in ('M','S'):
   rr=[]
   for x in rows:
    if x['sector']!=tag:continue
    g=x['group']=cluster(x); rid=(x['source'],x['id'])
    if idx==0:disc.add(g);raw.add(rid)
    x['new_series']=idx==0 or (g not in disc and rid not in raw)
    # Persistent wiki states and all market families are kept out across splits.
    x['kept']=x['new_series'] or (tag=='S' and x['source']!='wikipedia')
    x['event']=g if tag=='M' or x['source']=='wikipedia' else g+'/'+d
    rr.append(x)
   sets.extend(rr)
   keep=[x for x in rr if x['kept']]
   audit[tag]=dict(verified=len(rr),kept=len(keep),groups=len({x['event'] for x in keep}),series_disjoint=sum(x['new_series'] for x in keep),last_ref=max(x['ref'] for x in keep))
   assert len(keep)>=30 and audit[tag]['groups']>=15
 D=panel['D'];train={x['event'] for x in sets if x['day']==D}
 assert not train.intersection(x['event'] for x in sets if x['day']!=D and x['kept'])
 assert max(x['ref'] for x in sets if x['day']==D)<anchor
 return sets,log
if __name__=='__main__':
 rows,log=frame();more,extra=frame(True)
 dump(OUT/'selection.json',log)
 for d,a in log['days'].items():print(d,a['history']['timestamp'],a['freeze'],a['M'],a['S'])
 print('earlier candidate V1 market upper bound',log['first_V1_market_upper'])
 assert {x['k'] for x in rows}=={x['k'] for x in more if not any(x['imputed'])}
 # Do not redistribute free text or outbound question links.
 for x in more:x['title']=x['url']=''
 table('matched.csv',[{k:pack(v) if isinstance(v,list) else v for k,v in x.items()} for x in more])
 print(hashlib.sha256((OUT/'matched.csv').read_bytes()).hexdigest())
