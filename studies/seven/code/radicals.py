"""Independent closed-form evaluation using outward-rounded integer intervals."""
from pathlib import Path
from math import isqrt
D=10**1030
def number(n):
    return n if isinstance(n,I) else I(n*D,n*D)
class I:
    def __init__(self,x,y):
        assert x<=y
        self.x=x
        self.y=y
    def __add__(a,b):
        b=number(b)
        return I(a.x+b.x,a.y+b.y)
    __radd__=__add__
    def __neg__(a):return I(-a.y,-a.x)
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        b=number(b)
        endpoints=[x*y for x in (a.x,a.y) for y in (b.x,b.y)]
        return I(min(endpoints)//D,-(-max(endpoints)//D))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=number(b)
        assert b.x>0
        return a*I(D*D//b.y,-(-D*D//b.x))
    def __rtruediv__(a,b):return number(b)/a
    def sqrt(a):return I(isqrt(a.x*D),isqrt(a.y*D)+1)
    def digits(a):
        l=a.x//10**30
        assert l==a.y//10**30
        s=str(l).zfill(1001)
        return s[0]+'.'+s[1:]
r=number(2).sqrt()
k=1+r
A=r-(2-r).sqrt()
B=k-(2+r).sqrt()
t=A/2+((A/2)*(A/2)+B).sqrt()
a=1/(t*t+2*t+k)
c=a*t*t
d=r/2-k*c
b=k*a
result=[x.digits() for x in (t,a,c,d,a*a*a*a*c*c*d)]
assert __debug__ and result==Path(__file__).with_name('digits.txt').read_text().splitlines()
print('Closed form matches all 5000 decimal places')
