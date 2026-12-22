"""Exact arithmetic in Q(sqrt(13)), independent of the permutation search.
Use Python 3.10+, no external packages. Each result below is checked, not assumed.
"""
from fractions import Fraction as F
from dataclasses import dataclass
from itertools import combinations
from math import prod

def need(test):
    if not test:raise ArithmeticError("certificate failed")

@dataclass(frozen=True)
class S:
    x:F
    y:F=F(0)
    def __add__(a,b):
        b=cast(b)
        return S(a.x+b.x,a.y+b.y)
    __radd__=__add__
    def __neg__(a):return S(-a.x,-a.y)
    def __sub__(a,b):return a+-cast(b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        b=cast(b)
        return S(a.x*b.x+13*a.y*b.y,a.x*b.y+a.y*b.x)
    __rmul__=__mul__
    def __truediv__(a,b):
        b=cast(b)
        return a*S(b.x,-b.y)*F(1,b.x*b.x-13*b.y*b.y)
    def __rtruediv__(a,b):return cast(b)/a
    def __pow__(a,n):
        need(isinstance(n,int) and n>=0)
        return prod([a]*n,start=S(F(1)))
    def sign(a):
        if a.x*a.y>=0:return (a.x+a.y>0)-(a.x+a.y<0)
        return (1 if a.x>0 else -1)*(1 if a.x*a.x>13*a.y*a.y else -1)
    def __lt__(a,b):return (a-b).sign()<0
    def __le__(a,b):return (a-b).sign()<=0
    def __gt__(a,b):return (a-b).sign()>0
    def __ge__(a,b):return (a-b).sign()>=0

def cast(b):return b if isinstance(b,S) else S(F(b))
a=(7-S(0,1))/12
b=F(1,2)-a
c=(1-a)/2
need(F(1,4)<a<F(1,3) and 12*a*a-14*a+3==cast(0))
need(2*a+2*b==2*c+a==cast(1) and 2*a+c<1)
# Two end rows, a pair on the right, and two in the central void.
sides=[a,a,b,b]
boxes=[(sum(sides[:i]),y*(1-s),s) for y in (0,1) for i,s in enumerate(sides)]
boxes.extend([(1-a,b,a),(1-a,b+a,a),(0,c*F(-1,2)+F(1,2),c),(c,(1-c)/2,c)])
for x,y,s in boxes:need(s>0 and x>=0 and y>=0 and x+s<=1 and y+s<=1)
for (x,y,s),(u,v,t) in combinations(boxes,2):need(x+s<=u or u+t<=x or y+s<=v or v+t<=y)
# No full axis-aligned cut. A cut can be shifted to a square edge.
for axis in (0,1):
    for item in boxes:
        for x in (item[axis],item[axis]+item[2]):
            if 0<x<1:need(any(row[axis]<x<row[axis]+row[2] for row in boxes))
P=prod(s for x,y,s in boxes)
need(P==a**6*b**4*c**2)
reference=F(9,2**26)
need(F(14639844462825,10**20)<P<F(14639844462826,10**20))
need(F(10916259,10**7)<P/reference<F(10916260,10**7))
need(F(1,6830674)<P)
need(F(1,6**9)<P)
need(F(1,5**10*4**8)*F(11,60)**3<P**2)
L=1/a
M=1/(2*c)
H=1/b-1/a
need(min(L,M,H)>0 and L==M+2*H and 2*(L+M+H)==cast(12))
for chain in [(0,1,2,3),(4,5,6,7),(8,10,11),(9,10,11),(2,6,8,9),(3,7,8,9)]:
    need(sum(boxes[i][2] for i in chain)==cast(1))
    need(any(all(boxes[i][d]+boxes[i][2]<=boxes[j][d] or boxes[j][d]+boxes[j][2]<=boxes[i][d]
                 for i,j in combinations(chain,2)) for d in [0,1]))
print("PASS exact witness, 66 pairs, 6 chains, no first cut, weights, all thresholds")
print("P =",P.x,"+",P.y,"* sqrt(13)")
print("P in (1.4639844462825e-7, 1.4639844462826e-7)")
print("Gain over 9/2^26 in (9.16259%, 9.16260%)")
if __name__=='__main__':
    for i,(x,y,s) in enumerate(boxes):
        print(i,*[(cast(t).x,cast(t).y) for t in (x,y,s)])
