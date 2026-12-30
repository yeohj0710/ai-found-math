"""Illustrate the one-dimensional game in (3) by interval brackets.
No part of the theorem relies on this numerical experiment.
"""
from math import isqrt
from pathlib import Path
import csv
import sys
from normal import S, P, critical, q_interval, up
# lambda in percent. Each distribution is normalized by its own total weight.
# The first list gives r times 100000. The second gives x/a times 10000.
EXAMPLES = {
 60: ([(0,681),(95920,319)], [(-10000,178),(11000,822)]),
 75: ([(0,431),(82323,528),(99097,39),(99967,2)],
      [(-10000,172),(5400,102),(9100,26),(9850,5),(10000,695)]),
 90: ([(0,258),(57800,413),(85000,209),(94950,79),(98328,27),(99440,9),
       (99810,3),(99940,1),(99980,1)],
      [(-10000,79),(-1450,124),(3500,104),(6278,70),(7860,45),(8880,27),
       (9430,19),(9720,9),(9860,5),(9940,3),(10000,515)]),
 95: ([(0,2140),(51950,3710),(79200,2210),(90980,1080),(96190,490),
       (98360,217),(99310,89),(99710,36),(99880,15),(99950,6),(99990,4)],
      [(-8100,59),(-1500,114),(2600,116),(5200,88),(6940,63),(8000,44),
       (8740,31),(9210,21),(9510,14),(9700,9),(9830,6),(9900,4),
       (9940,2),(10000,433)])
}

def scaled(x, den, a):
    """Enclose x*a/den. The endpoints of a have scale S."""
    lo,hi=a if x>=0 else a[::-1]
    return x*lo//den,up(x*hi,den)

def lower(lam,support,n):
    # For x=t a, with t fixed, d_r(x) has no interior minimum in r.
    # Use the left limit at r=1, which never exceeds its assigned value.
    a=critical(100-lam,100)
    pts=[(t,w*q_interval(scaled(t,10000,a)[1])[0]) for t,w in support]
    assert all(t>=-10000 and w>0 for t,w in pts)
    h=n*n
    prev=None
    ans=None
    for j in range(n+1):
        r=h-j*j
        if j==0:
            curr=[P if t>10000 else P//2 if t==10000 else 0 for t,w in pts]
        else:
            v=isqrt((h*h-r*r)*S*S)
            curr=[]
            for t,w in pts:
                num=10000*h-t*r
                den=10000*(v if num>=0 else v+1)
                u=scaled(num*S,den,a)[1]
                curr.append(q_interval(u)[0])
        if prev is not None:
            val=sum(min(x,y)*w for x,y,(_,w) in zip(prev,curr,pts))
            if ans is None or val<ans:
                ans=val
        prev=curr
    return ans*10**6//(sum(w for _,w in support)*P*P)

def upper(lam,support,n):
    # Q(x) decreases, the conditional failure probability increases.
    a=critical(100-lam,100)
    h=100000
    pts=[(r,w,isqrt((h*h-r*r)*S*S)) for r,w in support]
    assert all(0<=r<h and w>0 for r,w,_ in pts)
    mass=sum(w for r,w,_ in pts)
    x=-a[1]
    step=up(S,n)
    ans=q_interval(5*S)[1]*mass*P
    while x<5*S:
        y=x+step
        val=0
        for r,w,v in pts:
            b=h*a[0]-r*y
            t=b*S//(v+1 if b>=0 else v)
            val+=w*q_interval(t)[1]
        ans=max(ans,q_interval(x)[1]*val)
        x=y
    return up(ans*10**6,mass*P*P)

def calculate(n):
    for lam,(rs,xs) in EXAMPLES.items():
        lo=lower(lam,xs,n)
        hi=upper(lam,rs,n)
        assert 0<lo<=hi
        k=100-lam
        yield lam,lo,hi,k*k*10**7//hi,up(k*k*10**7,lo)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    rows=list(calculate(4096))
    if sys.argv[1:]==["show"]:
        for row in rows:
            print(*row,sep=",")
    else:
        assert len(sys.argv)==1
        with Path(__file__).with_name("brackets.csv").open(encoding="utf8",newline="") as f:
            saved=[tuple(map(int,row)) for row in list(csv.reader(f))[1:]]
        assert rows==saved
        print("Matched",len(rows),"game brackets.")
