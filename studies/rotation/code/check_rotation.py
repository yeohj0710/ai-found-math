"""Exact checks of the real and virtual cut weights and the six-square path."""
from fractions import Fraction as F
from itertools import combinations

def check(m):
    # Coordinates in units of 1/(m^2-1). Each weight is multiplied by m.
    a,b=m,m-1
    c=m*b
    d,h=2*m-1,m*(m-2)
    P=m*(m+1)-d
    assert P>=d>0 and h>=0
    y=sorted(set(range(0,c+1,a)) | set(range(0,c+1,b)))
    big=[0]*(m-1)
    strip=[0]*m
    for lo,hi in zip(y,y[1:]):
        assert hi-lo>=1
        w=(hi-lo)*(m-2)
        big[lo//a]+=w
        strip[lo//b]+=w
    assert all(w+d==m*m-1 for w in big)
    assert all(w+2*d==m*(m+1) for w in strip)
    n=0
    for i in range(1,m):
        top=[P]*(m+1)
        for j in range(m-1):
            k=j if j<i else j+2
            left=j*a+(b if j>=i else 0)
            overlap=min(left+a,(k+1)*b)-max(left,k*b)
            assert overlap>=1
            top[k]+=d
        virtual=0
        for k in (i,i+1):
            overlap=min(i*a+b,(k+1)*b)-max(i*a,k*b)
            if overlap==0:
                assert i==m-1 and k==m-1
                virtual+=1
            else:
                assert overlap>=1
            top[k]+=d
        assert virtual==int(i==m-1)
        assert all(w==m*(m+1) for w in top)
        assert P+(m+1)*d+h*(m-1)==m*(m*m+2)
        n+=1
    return n

def sharp(e):
    a,b=F(2,3),F(1,3)
    g,t,u,v=a-2*e,b+2*e,b-e,b+e/2
    tiles=[(0,0,g),(0,1-t,t),(t,1-u,u),(t+u,1-u,u),(1-v,0,v),(1-v,v,v)]
    for x,y,s in tiles:
        assert 0<s<=1 and 0<=x<=1-s and 0<=y<=1-s
    for (x,y,s),(X,Y,S) in combinations(tiles,2):
        assert x+s<=X or X+S<=x or y+s<=Y or Y+S<=y
    ratio=(g*t*u**2*v**2)/(a*b**5)
    assert ratio==(1+6*e)*(1-3*e)**3*(1+F(3,2)*e)**2<1
    assert F(33)<(1-ratio)/e**2<F(34)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    print('Cut layouts checked, m=2..150:',sum(check(m) for m in range(2,151)))
    for j in range(1,101):
        sharp(F(j,101000))
    print('Six-square perturbations checked:',100)

def threshold(m):
    # Common denominator 2m*2m^3*(m^2-1), evaluated at the stated endpoint.
    # Width inequalities are affine in epsilon, so the interior follows as well.
    l=m-1
    denom=4*m**4*(m*m-1)
    a=denom*m//(m*m-1)
    b=denom//(m+1)
    eps=b//(2*m**3)
    g=a-eps
    r=b+l*l*eps//(2*m)
    t=b+l*eps
    u=b-l*l*eps//2
    assert 0<u<b<t<g
    assert l*t+2*u==denom and l*g+r<denom
    assert l*g+t==denom and m*r+u==denom
    for i in range(m):
        assert i*t<=i*g and i*g+r<=i*t+2*u
    base=l*l*(g-a)
    small=l*(t-b)+2*(u-b)+m*(r-b)
    assert base==-2*small and small>0
    assert (a*a<=2*b*b)==(m>=4)
    return m

if __name__=='__main__':
    print('Slope perturbation layouts tested:',sum(threshold(m) for m in range(2,501)))
