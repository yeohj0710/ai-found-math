"""Rational certificates for the bounds in proof.md. No approximate constants."""
from fractions import Fraction as F
from math import isqrt
import check3
if not __debug__:
    raise RuntimeError("Run without -O")
Q=10**20
def root(t):
    u=isqrt(t.numerator*Q**2//t.denominator)
    l,h=F(u,Q),F(u+1,Q)
    assert l*l<=t<h*h
    return l,h
l,h=root(F(1,2))
r,R=1-h,1-l
a,A=(1-root(R)[1])**2,(1-root(r)[0])**2
p,P=a*r*r,A*R*R
assert F('0.0180581324957567') < p <= P < F('0.0180581324957568')
assert F(4,243)<p and F(check3.P,check3.N**3)<p
assert 2*R<F(check3.S,check3.N)<=F('.586')
assert a/R>F('.718') and 2*(R-a)<F('.166')
assert 1+1/root(F('.166'))[0]<F('3.46')
assert F('3.46')*F('.003')<F('.0104')
assert A+F('.718')*F('.003')<F('.213')
assert 2*(1+F('.2915')-F('.213'))>=F('2.157')
assert 1+F('.213')-F('.2915')<F('.922')
assert F('.718')*F('2.157')-F('.922')>(F('.166')+F('.0104'))*F('3.46')
m=F('.216')
assert 1/(256*P)>m and 2*R-m<F('.370')
assert root(F(2))[1]*(F('.5')-m)<F('.402')<2*m
assert 4*m-1==F('-.136') and 4*F('.370')-1==F('.48')
assert 4*(2*R)-2<F('.344') and F('-.136')*F('.48')>F('-.066')
assert 16*m*m-1>F('-.254') and 16*R*R-1<F('.38')
assert 4*F('1.136')**2<F('5.2') and 4>15*F('.066')
assert 6-F('.344')**2/2>F('5.9')>F(7,2)*F('1.1')**2
assert 1+F('.344')/4<F('1.1')
assert F(7,2)/F('5.2')>F('.67')>F(4,3)*F('.38')
print("Rational bounds OK. 0.0180581324957567 < P3 < 0.0180581324957568")
check3.run()
