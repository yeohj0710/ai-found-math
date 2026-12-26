"""Check selected panels, sensitivity analyses and exact fixed-score differences.
This check does not import the optimizer or use its implementation of band integrals.
"""
from verify import read, increments, weights, adj, F, P
from collections import defaultdict
from datetime import datetime, timedelta
from functools import lru_cache
import json

def load(name):
    return json.loads((P/name).read_bytes())

def dec(ds):
    return '|'.join(f'{float(v):.10f}' for v in ds)

def label(ds):
    return 'strict' if max(ds)<0 else 'weak' if max(ds)==0 else 'partial' if min(ds)<=0 else 'none'

def panel_check():
    assert __debug__
    names='ADGOX'
    anchors=load('sources.json')['anchors']
    units=load('selection.json')
    days=sorted(units['days'])
    start=days[0]
    assert [(datetime.fromisoformat(d)-datetime.fromisoformat(start)).days for d in days]==[0,84,112]
    assert not any(d.endswith('12-06') for d in days)
    assert len(read('panels'))==24 and int(units['first_V1_market_upper'])<30
    candidates={r['r']:r for r in read('eligible')}
    chosen=read('panels')[1]
    assert [chosen[t] for t in ('D','V1','V2')]==days
    groups=json.loads(chosen['rids'])
    for j,rs in enumerate(groups):
        assert len(rs)==5 and [x['r'] for x in units['runs'][j]]==rs
        runs=[candidates[str(x)] for x in rs]
        assert [x['parent'] for x in runs]==['Anthropic','DeepSeek','Google','OpenAI','xAI']
        for i,x in enumerate(runs):
            assert x['sha']==units['runs'][j][i]['sha'] and x['day']==days[j]
            assert x['question']==days[j]+'-llm.json'
            assert all(x[c]==candidates[str(groups[0][i])][c] for c in ('model','slug','variant','run','org'))
            assert x['file'].split('/')[-1][11:]==candidates[str(groups[0][i])]['file'].split('/')[-1][11:]
    pool=defaultdict(list)
    D=datetime.fromisoformat(anchors[start]['timestamp'])
    for r in read('matched'):
        d=r['day']
        assert d in days and r['direction']=='[]' and r['y'] in ('1','0')
        due=datetime.fromisoformat(r['due'])
        ref=datetime.fromisoformat(r['ref'])
        assert due<ref<=due+timedelta(days=56)
        assert d==r['due'][:10] and r['freeze'][:10]<d
        assert ref.date()<=datetime.fromisoformat(anchors[d]['timestamp']).date()
        if d!=start:
            assert D<datetime.fromisoformat(r['freeze'])<datetime.fromisoformat(anchors[d]['first_publication']['at'])
        r['probs']=tuple(map(F,json.loads(r['p'])))
        r['flags']=tuple(json.loads(r['imputed']))
        assert all(not f or p==F(1,2) for p,f in zip(r['probs'],r['flags']))
        if r['kept']=='True':pool[r['sector'],d].append(r)
    @lru_cache(None)
    def rows(s,d,mode='primary'):
        rr=[x for x in pool[s,d] if mode=='include' or not any(x['flags'])]
        if mode in ('fresh','new_vs_both'):
            seen={x['group'] for day in days if day<d and (day==start or mode=='new_vs_both')
                  for x in rows(s,day)}
            rr=[x for x in rr if x['group'] not in seen and x['new_series']=='True']
        return rr
    for x in read('coverage'):
        s,d=x['tag'],x['day']
        rr=rows(s,d,x['variant'])
        assert (len(rr),len({t['event'] for t in rr}),sum(int(t['y']) for t in rr))==tuple(int(x[c]) for c in ['n','events','yes'])
        if x['variant']=='primary':
            assert len(rr)>=30 and int(x['events'])>=15
            if d!=start:
                assert not {t['event'] for t in rr}&{t['event'] for t in rows(s,start)}
    certs={(r['case'],r['rivals']):r for r in read('certificates') if r['day']==start}
    lock=load('lock.json')
    @lru_cache(None)
    def costs(case,d,mode):
        s,m,_=case.split('_')
        rr=rows(s,d,mode)
        return [(x,tuple(((p-int(x['y']))**2,increments(p,int(x['y']),int(m))) for p in x['probs'])) for x in rr]
    @lru_cache(None)
    def totals(case,d,mode):
        items=costs(case,d,mode)
        n=len(items)
        return [(sum(b for b,v in col)/n, [sum(band)/n for band in zip(*(v for b,v in col))])
                for col in zip(*(v for x,v in items))]
    fixed=read('fixed')
    later=0
    for r in fixed:
        c,d=r['case'],r['day']
        a=r['variant'].removesuffix('_strict')
        strict=r['variant'].endswith('_strict')
        g=r['target']
        assert lock[c]['picks'][r['k']]==g and names[lock[c]['leader']]==r['L']
        w=weights(certs[c,g],strict)
        assert F(r['lam'])==sum(w.values())
        vals=totals(c,d,a)
        assert len(costs(c,d,a))==int(r['n'])
        b=[v[0] for v in vals]
        z=[adj(*v,w) for v in vals]
        L=names.index(r['L'])
        diff=[z[names.index(i)]-z[L] for i in g]
        assert label(diff)==r['status'] and dec(z)==r['scores_ADGOX']
        assert dec([b[names.index(i)]-b[L] for i in g])==r['brier_diff']
        assert list(map(F,r['exact_fixed_diff'].split('|')))==diff and dec(diff)==r['fixed_diff']
        assert sum(v<=0 for v in diff)==int(r['n_pass']) and sum(v<0 for v in diff)==int(r['n_strict'])
        later+=d!=start and a=='primary'
    @lru_cache(None)
    def grouped(case,d,g,how):
        w=weights(certs[case,g])
        L=lock[case]['leader']
        diffs=defaultdict(list)
        for x,vs in costs(case,d,'primary'):
            raw=adj(*vs[L],w)
            diffs[x[how]].append([adj(*vs[names.index(i)],w)-raw for i in g])
        sums={k:[sum(col) for col in zip(*ls)] for k,ls in diffs.items()}
        total=[sum(col) for col in zip(*sums.values())]
        counts={k:len(ls) for k,ls in diffs.items()}
        return total,sums,counts
    deletions=0
    for how,fn,field in [('event','leave_event','removed'),('source','leave_source','change')]:
        for r in read(fn):
            c,d,g=r['case'],r['day'],r['fixed_rivals']
            k=r[field]
            total,parts,sizes=grouped(c,d,g,'event' if k=='equal-event' else how)
            if k=='equal-event':
                ds=[sum(x[i]/sizes[k0] for k0,x in parts.items())/len(parts) for i in range(len(g))]
            else:
                n=sum(sizes.values())-sizes[k]
                assert n==int(r['n'])
                ds=[(x-y)/n for x,y in zip(total,parts[k])]
            assert label(ds)==r['fixed_outcome'] and dec(ds)==r['fixed_diff']
            deletions+=1
    print('PASS eligibility, coverage and chronology.',len(fixed),'fixed rows,',
          later,'primary holdout rows,',deletions,'deletion and group-weight checks.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    panel_check()
