"""An exact near-optimality certificate for EACH FIXED ONE-PARAMETER FAMILY,
not an upper bound over all configurations. Uses Python's standard library.
Run 'python families.py' beside constructions.py, verify.py and triangles.json.
"""
from fractions import Fraction
from pathlib import Path
import json
from constructions import Q,S,num,five,six,twelve,case
from verify import check,sign,certify,orient
from itertools import combinations

def twelve1(b):
    return twelve(b,11*b/4-2+3*S/4)
def sg(q):
    return sign((q.a,q.b))
def inv(q):
    d=q.a*q.a-3*q.b*q.b
    return Q(q.a/d,-q.b/d)
def length(p,r):
    # Only the first edge, axis-aligned in all three templates.
    x=num(r[0])-num(p[0]);y=num(r[1])-num(p[1])
    check(sg(x)==0 or sg(y)==0,'not an axis base')
    return x*sg(x)+y*sg(y)
def diff(A,B):
    return [num(y)-num(x) for x,y in zip(A,B)]
def parallel(a,b):
    x,y=a;u,v=b
    return sg(x*v-y*u)==0 and sg(x*u+y*v)>0
def side(t,i):
    return diff(t[i],t[(i+1)%3])
def edge_options(ts,i,j):
    return {(a,b,k) for a,b in ((i,j),(j,i)) for k in range(3)
            if all(orient(ts[a][k],ts[a][(k+1)%3],r)<=0 for r in ts[b])}
def audit(fn,number,params,ref):
    t=Q(params)
    delta=Fraction(1,10**7)
    ts=[fn(t-delta),fn(t),fn(t+delta)]
    cs=[case(x) for x in ts]
    check(cs[1]==ref,'configuration mismatch')
    for c in cs:certify(c)
    for i in range(number):
        for k in range(3):
            check(parallel(side(ts[0][i],k),side(ts[2][i],k)),'edge direction changed')
    for i,j in combinations(range(number),2):
        check(edge_options(cs[0]['vertices'],i,j)&edge_options(cs[2]['vertices'],i,j),'no shared separator')
    # All vertices are affine in the parameter by construction. Each corresponding
    # edge has fixed direction, and a common separating edge works at both ends.
    # Thus inclusions and separations interpolate throughout the bracket.
    sides=[[length(a,b) for a,b,_ in tri] for tri in ts]
    slopes=[(z-x)/(2*delta) for x,z in zip(sides[0],sides[2])]
    deriv=[sum((s*inv(x) for s,x in zip(slopes,ls)),Q(0)) for ls in sides]
    check(sg(deriv[0])>0 and sg(deriv[2])<0,'root not bracketed')
    check(sg(Q('0.000001')-deriv[1])>0 and sg(Q('0.000001')+deriv[1])>0,'derivative too large')
    # log P is strictly concave wherever all signed template sides are positive.
    # The unique maximizer is in the bracket. By the tangent inequality the
    # log gap is < 10^-6 * 10^-7. exp(gap) <= 1/(1-gap) < 1+10^-12.
    print('PASS n=%d, t=%s, relative gap < 1e-12 in this signed affine family'%(number,params))
if __name__=='__main__':
    refs=json.loads(Path(__file__).with_name('triangles.json').read_text('utf8'))['cases']
    for n,fn,s in [(5,five,'0.6305996'),(6,six,'0.5451462'),(12,twelve1,'0.38688546')]:
        audit(fn,n,s,refs[n-5])
