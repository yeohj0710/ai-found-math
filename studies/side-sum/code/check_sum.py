"""Exact checks for the side-sum note. Python 3, standard library only.
Run python check_sum.py. No data files and no network access are needed.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb

def geometry(k,z):
    l=k-1
    A=l*l+(2*l*l-1)*z+(2*l*l-l-1)*z*z
    B=l+(2*l*l-1)*z
    r=B/A
    Y=r*z
    p=z*(1-Y)
    D=p-Y
    U=1+z
    x=U-D/l
    L=x+l*U-p
    h=L/l
    b=h+x-U
    y=L-(l-1)*b
    H=k*h
    a=(L-x)/(l-1)
    X=y-x+p
    assert X==r*U and p+z*Y==z and D+z*X==z
    assert l*x-(L-x)==Y and y-b==D
    squares=[]
    def axis(i,j,w):
        squares.append((i,j,w,F(0)))
    for i in range(k):axis(0,i*h,h)
    for i in range(l):axis(h,i*x,x)
    for i in range(l-1):
        for j in range(l-1):axis(h+x+i*a,j*a,a)
    axis(h,H-y,y)
    for i in range(l-1):axis(h+y+i*b,H-b,b)
    for i in range(l-1):axis(H-(i+1)*U,L-x,U)
    squares.append((H-l*U+z,L-x,F(1),z))
    return squares,H,r

def two_rows(z,k=16):
    """Section 4, on the scale of a k by k box."""
    assert k>=16 and F(1,2)<=z<=1
    w=(1+8*z/7)/(1+z+z*z)
    B=w*(1+z)
    d=1/(14*B+13)
    g=14*d
    a,b,c=1+d,1-13*d,1-d
    assert b==B*g and a+b>0 and c>0
    pieces=[(F(i),F(j),F(1),F(0)) for i in range(k) for j in range(k)
            if i>=16 or j>=16 or j<14]
    pieces.extend((i*a,F(14),a,F(0)) for i in range(14))
    pieces.extend([(14*a,F(14),b,F(0)),(16-c,F(14),c,F(0))])
    pieces.extend((i*c,16-c,c,F(0)) for i in range(15))
    pieces.append((16-a,16-a,a,F(0)))
    pieces.append((14*a+z*g*w,14+b,g*w,z*g*w))
    assert len(pieces)==k*k+1
    assert sum(p[2] for p in pieces[:-1])==k*k-g
    assert w*w*(1+z*z)>1
    if z==1: assert d==F(1,33) and g*w==F(10,33)
    return pieces

def vertices(square):
    x,y,u,v=square
    return [(x,y),(x+u,y+v),(x+u-v,y+v+u),(x-v,y+u)]

def separate(P,Q):
    # The interior is to the left of each counterclockwise directed edge.
    for V,T in ((P,Q),(Q,P)):
        for (x,y),(u,v) in zip(V,V[1:]+V[:1]):
            if all((u-x)*(b-y)<=(v-y)*(a-x) for a,b in T):
                return True
    return False

def check_pairs(squares,H,k,z):
    assert len(squares)==k*k+1
    assert all(u>0 for _,_,u,v in squares)
    polys=[vertices(s) for s in squares]
    assert all(0<=c<=H for P in polys for pt in P for c in pt)
    for i,j in combinations(range(len(polys)),2):
        assert separate(polys[i],polys[j]),(k,z,i,j)

def verify_geometry(k,z):
    squares,H,r=geometry(k,z)
    check_pairs(squares,H,k,z)
    flat=sum(s[2] for s in squares[:-1])
    assert flat+1+r*z*z==k*H
    return flat,H

def verify(k,t):
    z,W=2*t/(1-t*t),(1+t*t)/(1-t*t)
    assert W*W==1+z*z
    flat,H=verify_geometry(k,z)
    score=(flat+W)/H
    return score

if __name__=='__main__':
    if not __debug__: raise SystemExit("Enable assertions, run without -O.")
    cases=[(4,F(1,16)),(4,F(10,161)),(5,F(2,21)),(6,F(1,9)),(7,F(1,8)),
           (8,F(1,7)),(10,F(1,6)),(12,F(2,11))]
    cases += [(k,F(1,d)) for d in (64,10**6) for k in (4,5,7)]
    for k,t in cases:
        score=verify(k,t)
        assert score>k
        if (k,t)==cases[0]: assert score==F(2190452873,547596200)
        if (k,t)==cases[1]: assert score>F(2190452873,547596200)
        print(k,t,score,format(float(score-k),'.12g'),comb(k*k+1,2))
    flat,H=verify_geometry(21,F(1))
    assert 0<21*H-flat and (21*H-flat)**2<2
    print("45 degrees, k=21, exact test",21*H-flat,"< sqrt(2)")
    t=F(2,9)
    z=2*t/(1-t*t)
    C=((1+t*t)/(1-t*t)-1-2*z**3/(1+2*z+2*z*z))/(1+z)
    assert C>F(12,1000)
    print("Limit constant",C,float(C))
    pairs=sum(comb(k*k+1,2) for k,t in cases)+comb(442,2)
    # The two formulas need only cover their respective intervals.
    # They need not specify identical configurations at their shared endpoint.
    flat,H=verify_geometry(16,F(1,2))
    assert (16*H-flat)**2<F(5,4)
    pairs+=comb(257,2)
    tests=[(16,F(1,2)),(16,F(3,4)),(16,F(1)),(17,F(2,3))]
    for k,z in tests:
        check_pairs(two_rows(z,k),F(k),k,z)
        pairs+=comb(k*k+1,2)
    print("Verified",len(cases)+2+len(tests),"packings and",pairs,"pairs.")
