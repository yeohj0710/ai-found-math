"""Exact certificate checker for regular triangles. Only Python's standard library.
Usage: python verify.py [triangles.json]. No optimizer, floating point or tolerances.
Each coordinate [a,b] represents (a + b sqrt(3))/D. Input lists three vertices.
"""
import sys,json
from pathlib import Path
from fractions import Fraction
from itertools import combinations

def check(ok,what):
    if not ok: raise ValueError(what)
def sub(u,v): return u[0]-v[0],u[1]-v[1]
def add(u,v): return u[0]+v[0],u[1]+v[1]
def mul(u,v): return u[0]*v[0]+3*u[1]*v[1],u[1]*v[0]+u[0]*v[1]
def sign(x):
    a,b=x
    if a*b>=0:return (a+b>0)-(a+b<0)
    delta=a*a-3*b*b
    return ((delta>0)-(delta<0))*(1 if a>0 else -1)
def vec(p,q): return sub(q[0],p[0]),sub(q[1],p[1])
def norm2(v): return add(mul(v[0],v[0]),mul(v[1],v[1]))
def orient(p,q,r):
    x,y=vec(p,q);X,Y=vec(p,r)
    return sign(sub(mul(x,Y),mul(y,X)))
def sep(a,b):
    # A line supporting an edge of a has b on its outside, allowing contact.
    for i in range(3):
        if all(orient(a[i],a[(i+1)%3],p)<=0 for p in b):return True
    return False
def compare(P,D2n,r):
    # Compare squared product P/D2n against a nonnegative rational squared.
    check(r>=0,'negative bound')
    return sign(sub(mul(P,(r.denominator**2,0)),(r.numerator**2*D2n,0)))
REF={5:Fraction('0.0542'),6:Fraction('0.0211'),12:Fraction('0.0000128')}
STEP={5:Fraction('0.0001'),6:Fraction('0.0001'),12:Fraction('0.0000001')}
def certify(t):
    n=t['n'];D=t['D'];tri=t['vertices']
    check(type(D) is int and D>0 and type(n) is int and n==len(tri)>0,'shape count or scale')
    P=(1,0)
    for i,a in enumerate(tri):
        check(len(a)==3 and all(len(p)==2 for p in a),'vertex count')
        for p in a:
            for c in p:
                check(len(c)==2 and all(type(v) is int for v in c),'integer coefficients required')
                check(sign(c)>=0 and sign(sub((D,0),c))>=0,('outside',i))
        check(orient(*a)>0,('orientation',i))
        ss=[norm2(vec(a[h],a[(h+1)%3])) for h in range(3)]
        check(ss[0]==ss[1]==ss[2] and sign(ss[0])>0,('not equilateral',i))
        P=mul(P,ss[0])
    for i,j in combinations(range(n),2):
        check(sep(tri[i],tri[j]) or sep(tri[j],tri[i]),('overlap',i,j))
    den=D**(2*n)
    lo,hi=Fraction(t['lower']),Fraction(t['upper'])
    check(compare(P,den,lo)>=0 and compare(P,den,hi)<0 and hi-lo<=lo/10**10,'product interval')
    if n in REF:
        check(lo>REF[n]+STEP[n],('did not beat reference plus one full final digit',n))
    return n*(n-1)//2
def main(path):
    root=json.loads(Path(path).read_text(encoding='utf-8'))
    cases=root['cases']
    check([t['n'] for t in cases]==list(range(5,31)),'incomplete set')
    pairs=0
    for t in cases:
        pairs+=certify(t)
        print('n=%2d   %s <= P < %s   OK'%(t['n'],t['lower'],t['upper']))
    print('PASS',len(cases),'cases,',sum(t['n'] for t in cases),'triangles,',pairs,'pair checks')
if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('triangles.json'))
