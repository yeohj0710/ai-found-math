"""100 common outcomes. Four reports per rival. Same Brier scores in all four panels."""
from solver import F, OUT, write, matrix, analyze, differences
from examples import vertices

def build():
    slots = [(1,24,36),(2,8,12),(3,0,7),(4,0,7)] + [(j,0,1) for j in range(5,11)]
    scenarios = dict(equal=F(1),higher=F(1,4),endpoint=F(0),impossible=F(-1,4))
    rows = []
    for j,plus,minus in slots:
        for sign,n in [(1,plus),(-1,minus)]:
            for ordinal in range(1,n+1):
                y = len(rows)%2
                lead = F(j if sign>0 else j-1,20)
                other = F(j-1 if sign>0 else j,20)
                row = dict(item=len(rows)+1,y=y,band_pair=j,slot=sign,ordinal=ordinal,L=abs(y-lead))
                for name,h in scenarios.items():
                    for rival in (1,2):
                        if j <= 2:
                            need = F(24,2*j-1)*(2*h-1 if j == rival else 1)
                        elif j <= 4:
                            need = -(3+4*h)
                        else:
                            need = F(-1)
                        assert need.denominator==1 and -minus<=need<=plus
                        p = other if sign*need>=ordinal else lead
                        row[name+str(rival)] = abs(y-p)
                rows.append(row)
    assert len(rows)==100 and sum(x['y'] for x in rows)==50
    for name,h in scenarios.items():
        data=[dict(y=x['y'],p=[x['L'],x[name+'1'],x[name+'2']]) for x in rows]
        S,U=matrix(data,20,True)
        assert [F(row[0],U) for row in S]==[F(z,4000) for z in (43,55,55)]
        L,by=analyze(S)
        assert L==0
        for i in (1,2):
            advantages=[F(4000*(x-y),U) for x,y in zip(S[0][1:],S[i][1:])]
            assert advantages[:2]==[24*(2*h-1 if i==j else 1) for j in (1,2)]
            assert advantages[2:4]==[-5*(3+4*h),-7*(3+4*h)]
            assert advantages[4:]==[-9,-11,-13,-15,-17,-19]
            assert sum(advantages)==-120
        for ids,res in by.items():
            expect=F(1,3) if len(ids)==1 else (1/(1+2*h) if h>=0 else None)
            assert res['t']==vertices(*differences(S,0,ids))==expect
        print(name,'L and rivals',*[F(r[0],U) for r in S],
              'individual',by[1,]['t'],by[2,]['t'],'joint',by[1,2]['t'],by[1,2]['status'])
    write('hundred.csv', rows)
if __name__=='__main__':
    build()
