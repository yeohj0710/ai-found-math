"""Replay the event-alias corrections without needing question text or a new download."""
from evaluate import DAYS, OUT, F, locked, fixed, matrix, applied, analyze, best, cut, asdec, percent, outcome, write
import csv, json
from pathlib import Path

def replay():
    records=[]
    with (OUT/'matched.csv').open(encoding='utf-8-sig') as f:
        for x in csv.DictReader(f):
            if x['sector']!='S' or any(json.loads(x['imputed'])):
                continue
            x['p']=list(map(F,json.loads(x['p'])))
            x['y']=int(x['y'])
            records.append(x)
    unmerge={
        '13332':'akrotirianddekhelia','13382':'akrotirianddekhelia',
        '13619':'gukeshd','13664':'gukeshd',
        '13630':'toxocariasisocularlarvamigransolm','13675':'toxocariasisocularlarvamigransolm',
        '9335':'toxocariasisviscerallarvamigransvlm','9383':'toxocariasisviscerallarvamigransvlm'}
    rule=locked()['S_20_sym']
    frozen=fixed(rule,2)
    table=[]
    for phase in ['initial','corrected']:
        def group(x):
            if phase=='initial' and x['k'] in unmerge:
                return 'S/'+x['source']+'/'+unmerge[x['k']]
            return x['group']
        seen={group(x) for x in records if x['day']==DAYS[0]}
        raw={(x['source'],x['id']) for x in records if x['day']==DAYS[0]}
        for j,d in enumerate(DAYS):
            rows=[]; changes=[]
            for x in records:
                if x['day']!=d:continue
                take=j==0 or x['source']!='wikipedia' or (group(x) not in seen and (x['source'],x['id']) not in raw)
                if take!=(x['kept']=='True'):
                    changes.append(int(x['k']))
                if take:rows.append(x)
            assert sorted(changes)==([[],[10467,10512],[9335,9383]][j] if phase=='initial' else [])
            S,U=matrix(rows,20,True)
            if not j:assert S==rule['S'] and U==rule['unit']
            L,sol=analyze(S,2)
            _,diff,_=applied(S,U,frozen)
            t=percent(cut(sol[best(sol,2)]))
            assert t==({'initial':['62.18017','91.37509','88.12525'],'corrected':['62.18017','71.83223','88.12524']}[phase][j])
            assert outcome(diff)==['weak','none','partial'][j]
            groups={group(x) for x in rows}
            table.append(dict(phase=phase,day=d,n=len(rows),groups=len(groups),extra_vs_corrected=json.dumps(sorted(changes)),
                              refitted_pct=t,fixed_AO_minus_X=asdec(diff),fixed_status=outcome(diff)))
    assert table[0]['groups']==236 and table[3]['groups']==235
    write('revision.csv',table)
    print('PASS',len(table),'event revisions. Discovery model scores and lock unchanged.')

if __name__=='__main__':replay()
