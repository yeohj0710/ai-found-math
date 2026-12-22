"""Rational checks for CommonAngle-EN-HJ-Yeo.tex (Python 3.10+).
These supplement the continuous proofs. They use no floating point numbers.
"""
from fractions import Fraction as F
from math import isqrt


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def chords(k, c, s):
    # Rigidly rotate a square. Intersect each of its four edges with x=shift+i.
    # Use vertices, independently of the formulas for the two extreme chords.
    H = k*(1+k*c*s)/(c+k*s)
    require(H > k and H*(c+s) <= k+k*s <= k+1, "scale and span")
    require((k-1)*H/c+(H*(c+s)-k)/(c*s) == k*k, "chord budget")
    vertices = [(H*s,0), (H*(c+s),H*s), (H*c,H*(c+s)), (0,H*c)]
    edges = list(zip(vertices, vertices[1:]+vertices[:1]))
    over = 0
    # Include a shift centred between the two extremal supporting lines.
    shifts = [F(2*j+1,18) for j in range(9)]+[(H*(c+s)-k)/2]
    for x in shifts:
        lengths = []
        for i in range(k+1):
            hits = [y0+(x+i-x0)*(y1-y0)/(x1-x0)
                    for (x0,y0),(x1,y1) in edges if min(x0,x1)<=x+i<=max(x0,x1)]
            if hits and max(hits)>min(hits):
                lengths.append(max(hits)-min(hits))
        if len(lengths)>k:
            over += 1
            require(sum(lengths)<=k*k, "extreme lines")
    require(over>0, "test coverage")
    return len(shifts),over


def bounds():
    require(8*16**2>9*15**2 and 8*36<17**2, "k >= 3")
    def lower(k):
        return 2-F(1,k*k)-F(8*k+12,15*k-4)
    require(lower(3)==F(373,369)>1,"wide strip")
    require(8*4+12*15>0,"decreasing rational term")
    require(3*F(1,4) > (F(4,3)**2-1)**2,"width factor k=2")
    require(F(4,1)/(F(4,3)+F(3,4))==F(48,25),"two-piece bound")
    require(F(49,32)>F(123,100)**2,"wide side")
    require(4*F(48,25)-3*F(123,100)==F(399,100)<4,"five pieces")
    require(F(10,8)**2 < 3*F(3,4)**2,"three and five pieces")
    require(F(1155,1000)**2>F(4,3) and F(2646,1000)**2>7,"radicals")
    require(F(7,4)-F(1155,1000)+11-4*F(2646,1000)>1,"seven pieces")
    # 3.14 < pi < 22/7. The Taylor polynomial decreases on this interval.
    x = F(157,900)
    require(F(11,63)<F(7,40) and 1-x*x/2+x**4/24<F(197,200),"10 degrees")
    gap = 3*F(3,200)*(1-3*F(7,40))/(1+3*F(7,40))
    require(gap==F(171,12200),"ten-piece gap")
    cap = (3-gap)*(1+F(22,7*720))
    require(cap<F(29991,10000),"mixed angles")
    print("Frame constants OK. Mixed-angle rational upper bound:",cap)


if __name__ == "__main__":
    bounds()
    for n in range(1,10001):
        m=isqrt(n)
        if m*m==n:
            continue
        k=m if (n-m*m)%2 else m+1
        a=(n-k*k-1)//2
        require(-k<a<k and k*k+2*a+1==n,"count parametrization")
    cases=shifts=over=0
    for k in range(1,21):
        for j in range(1,13):
            t=F(j,30 if k==1 else 26*k)
            c,s=(1-t*t)/(1+t*t),2*t/(1+t*t)
            require(c*c+s*s==1 and 0<s<=c and k*s<1,"sample angle")
            m,q=chords(k,c,s)
            cases+=1
            shifts+=m
            over+=q
    print("Counts 1..10000 OK.",cases,"angle/size pairs,",shifts,
          "shifts,",over,"with k+1 positive chords.")

