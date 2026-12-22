"""Run python -B check.py with assertions enabled. Rational inequalities only."""
from global8 import *
def local():
    assert Q('.20710')<a<Q('.20711') and Q('.14884')<b<Q('.14885')
    assert min(r0)>Q('.14')
    rows=[]
    for i,u,side in walls:
        v=[Q(0)]*24
        v[3*i+u]=Q(2*side-1);v[3*i+2]=Q(1)
        rows.append(v)
    for i,j in active:
        v=[Q(0)]*24
        for k,s in enumerate((-1,-1,1)):
            l=3*i+k;r=3*j+k
            v[l]=s*z0[l]+z0[r];v[r]=s*v[l]
        rows.append(v)
    V=inv(rows)
    grad=[Q(0),Q(0),Q(1)]*8
    grad[2::3]=[1/r for r in r0]
    m=[dot(v,grad) for v in tr(V)]
    assert all(v>0 for v in m)
    assert sum(m)<100 and sum(m[12:])<42
    assert inf(V)<20
    assert max(abs(sum(v[12:])) for v in V)<Q('1.1')
    assert max(abs(x/y) for v in V for x,y in zip(v,m))<Q('2.1')
    e=Q('1e-34')
    # Each pair row changes by <=12e in l1. Gradient l1 error <= 8e / .14^2.
    assert 8*e/Q('.14')**2<500*e
    assert (20*12+Q('2.1')*(1200+500))*e<Q('1e-20')
    assert 4*Q('1.1')+Q('2.1')*4*42<358
    assert Q('2.1')/(1-358*Q('.0014')-Q('1e-20'))<Q('4.3')
    assert Q('4.3')/(1-Q('2e-7'))<5
    # Slot for disk 9, distances relative to square center
    assert Q('.292')**2-Q('.123')**2>Q('.26')**2
    assert 2*Q('.10')**2<Q('.23')**2
    assert Q('.5')/Q('.085')<6 and 1+2+2+Q(8,6)>6
    assert 15*Q('1e-7')/Q('.085')<1
    tl,th=bounds(a/(b+e))[0],bounds((a+e)/b)[1]
    def crit(t):return 2*(1+2*t-2*t*t)/(t*t*(1+t))
    assert 1<tl<th<Q('1.18') and Q('.38008559')<crit(th)<crit(tl)<Q('.38008560')
    assert Q('1.28081')<Q(1,6)**9/((a+e)**4*(b+e)**4*(h-2*a))<Q(1,6)**9/((a*b)**4*(h-2*(a+e)))<Q('1.28082')
    assert int((a*b)**4*10**36)==int(((a+e)*(b+e))**4*10**36)
    print("Exact optimum truncated at 36 decimals: 0.%036d"%int((a*b)**4*10**36))
if __name__=='__main__':
    local()
    cert=Reader();cert.run()
    assert (cert.count,cert.depth,len(cert.close))==(39620,137,13)
    err=max(locate(row) for row in cert.close)
    assert err+Q('1e-34')<Q('.0014')
    print("All close cases localized within 0.0014. Rigidity bounds passed.")
