from fractions import Fraction as F
from math import gcd,lcm,cos,sin,pi,sqrt
from decimal import Decimal as D, localcontext, ROUND_FLOOR
from pathlib import Path
import json
from verify import certify
class Q:
    def __init__(self,a,b=0):self.a,self.b=F(a),F(b)
    def __add__(u,v):
        if not isinstance(v,Q):v=Q(v)
        return Q(u.a+v.a,u.b+v.b)
    __radd__=__add__
    def __neg__(u):return Q(-u.a,-u.b)
    def __sub__(u,v):return u+-v
    def __rsub__(u,v):return v+-u
    def __mul__(u,v):
        if not isinstance(v,Q):v=Q(v)
        return Q(u.a*v.a+3*u.b*v.b,u.a*v.b+u.b*v.a)
    __rmul__=__mul__
    def __truediv__(u,v):return u*F(1,v)
    def __float__(u):return float(u.a)+sqrt(3)*float(u.b)
    def dec(u):return D(u.a.numerator)/D(u.a.denominator)+D(3).sqrt()*D(u.b.numerator)/D(u.b.denominator)
def num(x):return x if isinstance(x,Q) else Q(x)
S=Q(0,1);H=S/2
def up(x,y,a):return [(x,y),(x+a,y),(x+a/2,y+H*a)]
def down(x,y,a):return [(x+a,y),(x,y),(x+a/2,y-H*a)]
def right(x,y,a):return [(x,y+a),(x,y),(x+H*a,y+a/2)]
def left(x,y,a):return [(x,y),(x,y+a),(x-H*a,y+a/2)]
def five(a):
    b=2*S/3-a;c=1-a/2;e=H*(1-3*b/2+S/3-c/3)
    return [up(1-a,H*b,a),down(1-b,H*b,b),down(0,1,c),up(1-3*b/2,0,b),right(0,1-S*c/3-e,e)]
def six(R):
    t=1-H*R;e=(1+2*S/3-5*R/6)/3;d=H*e
    return [left(1,R,1-R),left(t,1-e,e),right(t,R/2,R),up(1-S*R/3-d,0,d),right(0,1-2*e+S*t/3,e),left(1,0,R)]
def seven():
    a=Q(1)/2
    return [right(0,0,a),right(0,a,a),left(H*a,a/2,a),up(S/6,0,a),down(S/6,1,a),down(a,a,a),up(a,a,a)]
def eight():
    a=Q(1)/2
    return [up(0,0,a),up(a,0,a),down(a/2,H*a,a),down(0,1,a),down(a,1,a),up(a/2,1-H*a,a),right(0,S/6,1-S/3),left(1,S/6,1-S/3)]
def twelve(b,d):
    a=(1-b*S/3)/2
    t=H*d;x=1-H*b
    f=(x-t)*2*S/3
    e=1-S/6-f/2
    c=d
    g=H*(1-2*b+(1-t-e*S/3)*S/3)
    return [down(0,1,a),right(t,0,e),left(1,1-2*b,b),up(t+e*S/3,0,g),left(t,c-d/2,d),right(0,c,1-a*S/3-c),down(a,1,a),left(x,e-f/2,f),right(x,1-3*b/2,b),right(0,0,c),left(1,1-b,b),up(a/2,1-H*a,a)]
def numeric(n,shrink=1e-8):
    out=[]
    for row in Path(f'b{n}.tsv').read_text().splitlines():
        x,y,r,t=map(float,row.split())
        def q(v):return Q(round(v*10**13),0)/10**13
        x,y,u,v=map(q,[x,y,r*cos(t)*(1-shrink),r*sin(t)*(1-shrink)])
        out.append([(x+u,y+v),(x-u/2-H*v,y-v/2+H*u),(x-u/2+H*v,y-v/2-H*u)])
    return out
def case(tri):
    tri=[[(num(x),num(y)) for x,y in t] for t in tri]
    den=lcm(*(v.denominator for t in tri for p in t for c in p for v in [c.a,c.b]))
    with localcontext() as ctx:
        ctx.prec=80
        prod=D(1)
        for (x,y),(u,v),_ in tri:
            prod*=((u-x).dec()**2+(v-y).dec()**2).sqrt()
        unit=D(10)**(prod.adjusted()-12)
        lo=prod.quantize(unit,rounding=ROUND_FLOOR)
        entry=dict(n=len(tri),D=den,vertices=[[[[int(c.a*den),int(c.b*den)] for c in p] for p in t] for t in tri],lower=str(lo),upper=str(lo+unit))
    certify(entry)
    return entry
def generate():
    result=[]
    for n in range(5,31):
        if n==5:tri=five(Q('0.6305996'))
        elif n==6:tri=six(Q('0.5451462'))
        elif n==7:tri=seven()
        elif n==8:tri=eight()
        elif n==12:
            b=Q('0.38688546')
            tri=twelve(b,11*b/4-2+3*S/4)
        else:tri=numeric(n)
        t=case(tri);result.append(t)
        print(n,t['lower'],t['D'])
    Path('triangles.json').write_text(json.dumps(dict(cases=result),separators=(',',':')),'utf8')
if __name__=='__main__':generate()
