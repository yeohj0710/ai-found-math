"""Weighted AM-GM upper bounds for fixed directions and selected separations.
Requires only Python standard library and the files in this directory.
Each triangle has a free first vertex and a free positive scale.
"""
from pathlib import Path
import json
from fractions import Fraction as F
from itertools import combinations
from constructions import Q
from families import inv,sg
from verify import check,certify

def rowset(c):
    n,D=c['n'],c['D']
    pts=[[[Q(a,b)/D for a,b in p] for p in tri] for tri in c['vertices']]
    def diff(p,q):return [x-y for x,y in zip(p,q)]
    def dot(p,q):return p[0]*q[0]+p[1]*q[1]
    edge=[diff(t[1],t[0]) for t in pts]
    lengths=[x*sg(x)+y*sg(y) for x,y in edge]
    check(all(sg(x*y)==0 for x,y in edge),'axis bases required')
    offsets=[[[x*inv(l) for x in diff(p,t[0])] for p in t] for t,l in zip(pts,lengths)]
    def peak(values):return maxq(values)
    def row(i,u,j=None):
        # max u . (p_i + l_i v_ik) <= min u . (p_j + l_j v_jk)
        # For square walls replace RHS by support of the unit square.
        a=[Q(0)]*(3*n)
        a[3*i:3*i+3]=[*u,peak(dot(u,v) for v in offsets[i])]
        if j is None:return a,peak([Q(0),u[0],u[1]])
        a[3*j:3*j+3]=[-u[0],-u[1],peak(-dot(u,v) for v in offsets[j])]
        return a,Q(0)
    rows={}
    for i in range(n):
        for k,(x,y) in enumerate([(1,0),(0,1),(-1,0),(0,-1)]):
            rows['wall %d %d'%(i,k)]=row(i,[Q(x),Q(y)])
    for i,j in combinations(range(n),2):
        for h in (i,j):
            for k in range(3):
                dx,dy=diff(offsets[h][(k+1)%3],offsets[h][k])
                u=[dy,-dx] if h==i else [-dy,dx]
                if sg(peak(dot(u,p) for p in pts[i])+peak(-dot(u,p) for p in pts[j]))<=0:
                    rows['sep %d %d %d %d'%(i,j,h,k)]=row(i,u,j)
    return rows,lengths
def maxq(values):
    it=iter(values);a=next(it)
    for b in it:
        if sg(b-a)>0:a=b
    return a
def proof(c,data):
    certify(c)
    rows,L=rowset(c)
    n=len(L);total=Q(0);coeff=[Q(0)]*(3*n)
    for key,v in data.items():
        check(type(v) is int and v>0,'invalid multiplier')
        a,b=rows[key];total+=b*v
        coeff=[x+y*v for x,y in zip(coeff,a)]
    # The first vertex lies in [0,1]^2, so cancel negative translation
    # coefficients using p<=1. Drop positive ones using p>=0.
    for k,x in enumerate(coeff):
        if k%3!=2 and sg(x)<0:total-=x
    check(sg(total)>0,'positive bound')
    value=Q(1)
    for w,l in zip(coeff[2::3],L):
        check(sg(w)>0,'positive weights')
        value*=w*l
    # (total/n)^n / prod(w_i*l_i) is the upper / attained ratio.
    upper=Q(1)
    for _ in L:upper*=total/n
    check(sg(upper-value)>=0,'inconsistent bound')
    gap=(upper-value)*inv(value)
    print('n=%d, %d inequalities'%(n,len(data)))
    for k in range(18,0,-1):
        if sg(gap-Q(1)/10**k)<0:
            print('PASS fixed directions and listed separations, relative gap < 10^(-%d)'%k)
            break
    check(sg(gap-Q(1)/10**(13 if n==12 else 14))<0,'gap bound')
if __name__=='__main__':
    root=Path(__file__).parent
    cases=json.loads((root/'triangles.json').read_text('utf8'))['cases']
    cert=json.loads((root/'weights.json').read_text('utf8'))
    for n in (5,6,12):proof(cases[n-5],cert[str(n)])
