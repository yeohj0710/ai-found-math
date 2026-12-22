"""Independent numerical recovery via two variables, with no initial coordinates file."""
from decimal import Decimal as D,localcontext
from pathlib import Path
from math import prod
from flex import shape
if not __debug__:raise RuntimeError('assertions required')
class Dual:
 def __init__(s,x,a=0,b=0):
    if isinstance(x,Dual):s.v,s.a,s.b=x.v,x.a,x.b
    else:s.v,s.a,s.b=D(x),D(a),D(b)
 def __add__(s,t):
    t=Dual(t);return Dual(s.v+t.v,s.a+t.a,s.b+t.b)
 __radd__=__add__
 def __neg__(s):return Dual(-s.v,-s.a,-s.b)
 def __sub__(s,t):return s+(-t)
 def __rsub__(s,t):return -s+t
 def __mul__(s,t):
    t=Dual(t);return Dual(s.v*t.v,s.a*t.v+s.v*t.a,s.b*t.v+s.v*t.b)
 __rmul__=__mul__
 def inv(s):
    v=1/s.v;return Dual(v,-s.a*v*v,-s.b*v*v)
 def __truediv__(s,t):return s*Dual(t).inv()
 def __rtruediv__(s,t):return t*s.inv()
 def sqrt(s):
    v=s.v.sqrt();return Dual(v,s.a/(2*v),s.b/(2*v))
def system(a,b):
 f,q=shape(Dual(a,1,0),Dual(b,0,1))
 p=prod(v[2] for v in q)
 return f.v,(f.b*p.a-f.a*p.b)/p.v
with localcontext() as ctx:
 ctx.prec=390
 a,b=D('.20'),D('.15');h=D('1e-120')
 for _ in range(9):
    f,g=system(a,b)
    u,v=system(a+h,b);w,x=system(a-h,b)
    A,C=(u-w)/(2*h),(v-x)/(2*h)
    u,v=system(a,b+h);w,x=system(a,b-h)
    B,E=(u-w)/(2*h),(v-x)/(2*h)
    det=A*E-B*C
    a,b=a+(B*g-E*f)/det,b+(C*f-A*g)/det
 assert max(map(abs,system(a,b)))<D('1e-260')
 _,q=shape(a,b)
 out=[v for row in q for v in row]+[prod(t[2] for t in q)]
 digits=['0.%0210d'%int(v*10**210) for v in out]
 assert digits==Path(__file__).with_name('digits.txt').read_text().splitlines()
 print('Two-variable reconstruction matches 28 values to 210 decimals.')
