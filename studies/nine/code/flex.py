"""Directed fixed-point interval arithmetic for a continuous family of packings."""
from math import isqrt
from fractions import Fraction as Q
if not __debug__:raise RuntimeError('assertions required')
S=10**17
class I:
 __slots__='l','h'
 def __init__(self,l,h=None):
    if h is None:
        if isinstance(l,I):self.l,self.h=l.l,l.h
        else:
            q=Q(l)*S;self.l=q//1;self.h=-((-q)//1)
    else:self.l=l;self.h=h
    assert self.l<=self.h
 def __add__(x,y):
    y=I(y);return I(x.l+y.l,x.h+y.h)
 __radd__=__add__
 def __neg__(x):return I(-x.h,-x.l)
 def __sub__(x,y):return x+(-y)
 def __rsub__(x,y):return (-x)+y
 def __mul__(x,y):
    y=I(y);p=(x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h)
    return I(min(p)//S,-((-max(p))//S))
 __rmul__=__mul__
 def inverse(x):
    assert x.l*x.h>0
    return I(S*S//x.h,-((-S*S)//x.l))
 def __truediv__(x,y):return x*I(y).inverse()
 def __rtruediv__(x,y):return x.inverse()*y
 def sqrt(x):
    assert x.l>0
    return I(isqrt(x.l*S),1+isqrt(x.h*S))
 def __repr__(x):return str((x.l/S,x.h/S))
Z=I(0);O=I(1)
class J:
 # value, a, b, aa, ab, bb
 def __init__(self,v,a=Z,b=Z,aa=Z,ab=Z,bb=Z):
    self.t=v.t if isinstance(v,J) else (I(v),a,b,aa,ab,bb)
 def __add__(x,y):return J(*(a+b for a,b in zip(x.t,J(y).t)))
 __radd__=__add__
 def __neg__(x):return J(*(-a for a in x.t))
 def __sub__(x,y):return x+(-y)
 def __rsub__(x,y):return (-x)+y
 def __mul__(x,y):
    u,a,b,aa,ab,bb=x.t;v,c,d,cc,cd,dd=J(y).t
    return J(u*v,a*v+u*c,b*v+u*d,aa*v+2*a*c+u*cc,ab*v+a*d+b*c+u*cd,bb*v+2*b*d+u*dd)
 __rmul__=__mul__
 def chain(x,v,p,q):
    _,a,b,aa,ab,bb=x.t
    return J(v,p*a,p*b,p*aa+q*a*a,p*ab+q*a*b,p*bb+q*b*b)
 def sqrt(x):
    v=x.t[0].sqrt();p=1/(2*v)
    return x.chain(v,p,-2*p*p*p)
 def inv(x):
    v=1/x.t[0]
    return x.chain(v,-v*v,2*v*v*v)
 def __truediv__(x,y):return x*J(y).inv()
 def __rtruediv__(x,y):return x.inv()*y
 def logder(x):
    assert x.t[0].l>0
    p=1/x.t[0];return x.chain(Z,p,-p*p)
def shape(a,b):
 w=type(a)(2).sqrt();k=1+w
 m=(1+k).sqrt()-1
 p=a*m*m
 t=(1-w*a).sqrt()-a.sqrt()
 q=t*t
 x=q+2*(q*b).sqrt()
 t=(1-x+b).sqrt()-b.sqrt()
 r=t*t
 v=1-(1+1/w)*r
 def center(X,Y,R):
    i=v-X;j=v-Y
    return (i*i+j*j-R*R)/(w*(i+j)+2*R)
 c=center(a,k*a,a)
 l=v-c/w
 return c-center(x,1-b,b),[(p,p,p),(q,1-q,q),(a,k*a,a),(x,1-b,b),(k*a,a,a),(l,l,c),(1-r,1-r,r),(1-q,q,q),(1-b,x,b)]
def F(a,b):return shape(a,b)[0]
def bracket(a):
 l=I('.135');h=I('.165')
 assert F(a,l).h<0<F(a,h).l
 for k in range(18):
    m=(l+h)/2;v=F(a,m)
    if v.h<0:l=m
    elif v.l>0:h=m
    else:break
 return l,h
def test():
 from bounded import walls,active,edges
 # Each interval of a has a certified b bracket, with overlap at shared endpoints.
 opt=I('.20142307750698068');bestb=I('.14953892964344754')
 brackets=[];match=False
 MAX=0;count=0;last=None;lo=I('.190');hi=I('.212')
 stack=[I(lo.l,hi.h)]
 while stack:
    a=stack.pop()
    mid=(a.l+a.h)//2
    l,h=bracket(I(mid,mid))
    def split():
        assert a.h-a.l>10**7
        stack.extend((I(mid,a.h),I(a.l,mid)))
    # Enlarge to cover variation on this interval.
    t=10*(a.h-a.l)+100
    b=I(l.l-t,h.h+t)
    if a.h-a.l>S//4000 or F(a,I(b.l,b.l)).h>=0 or F(a,I(b.h,b.h)).l<=0:
        split();continue
    f,z=shape(J(a,O),J(b,Z,O));g=sum(r.logder() for x,y,r in z)
    if f.t[2].l<=0:split();continue
    slope=-f.t[1]/f.t[2]
    def dd(w):return w.t[3]+2*slope*w.t[4]+slope*slope*w.t[5]
    curv=dd(g)-g.t[2]/f.t[2]*dd(f)
    if curv.h>=0:split();continue
    q=[tuple(u.t[0] for u in row) for row in z]
    for i,(x,y,r) in enumerate(q):
        for axis,u in enumerate([x,y]):
            for side in (0,1):
                if (i,axis,side) not in walls:assert ((1-u if side else u)-r).l>0
    for i,j in edges:
        if (i,j) in active:continue
        x,y,r=q[i];u,v,s=q[j]
        assert ((x-u)*(x-u)+(y-v)*(y-v)-(r+s)*(r+s)).l>0
    # Square-root branch when solving for the top-right corner.
    assert (1-q[3][0]-q[6][2]).l>0
    if last is not None:
        aa,bb=last;assert aa.h==a.l
        assert max(bb.l,b.l)<min(bb.h,b.h)
        assert F(I(a.l,a.l),I(max(bb.l,b.l),max(bb.l,b.l))).h<0
        assert F(I(a.l,a.l),I(min(bb.h,b.h),min(bb.h,b.h))).l>0
    else:assert a.l==lo.l
    if a.l+10<opt.l<a.h-10:
        assert b.l+10<bestb.l<b.h-10
        match=True
    brackets.append((a.l,a.h,b.l,b.h))
    last=a,b;count+=1
    MAX=max(MAX,curv.h) if count>1 else curv.h
 assert match and last[0].h==hi.h and MAX<-48*S
 from pathlib import Path
 data=''.join('%d %d %d %d\n'%row for row in brackets)
 path=Path(__file__).with_name('intervals.txt')
 assert data==path.read_text('utf8')
 print('Intervals, curvature upper bound (rounded upward)',count,-((-MAX)//S))
if __name__=='__main__':test()
