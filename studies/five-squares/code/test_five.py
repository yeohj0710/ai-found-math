"""Additional checks for verify.py. These tests are not part of the proof."""
import json,gzip,math,random
from pathlib import Path
import verify as v
from itertools import product,combinations
from fractions import Fraction as F
if not __debug__:raise RuntimeError('Use normal Python without -O.')
def reject(fn):
    try:fn()
    except AssertionError:return
    raise RuntimeError("Accepted an incomplete or incorrect certificate")
file=Path(__file__).with_name('five.json.gz')
with gzip.open(file,'rt') as f:data=json.load(f)
reject(lambda:v.verify(data[:-1]))
node=data[0]
assert node[0]=='axis'
child=node.pop()
reject(lambda:v.verify(data))
node.append(child)
leaf=node[2]
assert leaf[0]=='end'
old=leaf[2:]
leaf[2:]=[1]
reject(lambda:v.verify(data))
leaf[2:]=old
reject(lambda:v.amgm([1]*5,2,1))
print("4 negative controls rejected")
# Finite rational sample from the equality family. Units are 1/60 of the box.
wins=0
for a,b,u,t,z in product(range(11),repeat=5):
    if a>min(u,t) or b>min(t,z):continue
    squares=[(0,a,30),(30,b,30),(0,30+u,20),(20,30+t,20),(40,30+z,20)]
    assert all(0<=x<=60-s and 0<=y<=60-s for x,y,s in squares)
    assert math.prod(s for x,y,s in squares)*108==60**5
    for (x,y,s),(X,Y,S) in combinations(squares,2):
        assert x+s<=X or X+S<=x or y+s<=Y or Y+S<=y
    wins+=1
print(wins,"rational equality examples")
# Direct vertex projections on a chosen separating normal. Randomized
# regression check of the interval rows, including reflection and axis swaps.
rng=random.Random(108)
for trial in range(4096):
    sg=rng.choice((-1,1))
    t=rng.choice((0,.25,.5,1,rng.random()))
    swap=trial%2
    p=(1,0,2,3,4) if swap else tuple(range(5))
    V=[0.]*25
    widths=[]
    for i in range(2):
        ang=rng.uniform(-math.pi/4,math.pi/4)
        c,d=math.cos(ang),math.sin(ang)
        s=rng.uniform(.05,.39)
        V[i]=s;V[5+i]=s*(c+abs(d));V[10+i]=s*(c-abs(d))
        pts=[(s*(a*c-b*d),s*(a*d+b*c)) for a,b in product((-1,1),repeat=2)]
        widths.append(max((y+sg*t*x if swap else x+sg*t*y) for x,y in pts))
        # Intersect a vertical line with the four edges independently.
        q=2.415*s-1.415*V[5+i]
        u=rng.uniform(-.99999,.99999)*q
        hits=[]
        for a,b in ((0,1),(1,3),(3,2),(2,0)):
            x,y=pts[a];X,Y=pts[b]
            if min(x,X)<u<max(x,X):hits.append(y+(Y-y)*(u-x)/(X-x))
        assert len(hits)==2 and abs(hits[1]-hits[0])>=2*s-1.e-12
    ratio=rng.random()
    dx=sum(widths)/(1+t*ratio);dy=sg*ratio*dx
    V[16],V[21]=(dy,dx) if swap else (dx,dy)
    state=v.ROOT
    for depth in range(4):
        state=next(z for z in v.children(state) if z[0]==sg and z[1]<=t*z[3]<=z[2])
        for b,*terms in v.interval(p,0,state):
            assert sum(V[i]*a for i,a in terms)<=b+1.e-6
print("4096 separating normals, 8192 chord samples")

