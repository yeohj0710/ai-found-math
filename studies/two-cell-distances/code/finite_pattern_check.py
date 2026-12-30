"""Small integer checks of the short-relation and local Jacobian arguments."""
from itertools import product, combinations_with_replacement
from math import gcd, factorial, prod
from collections import Counter
from random import Random

def rank(matrix):
    piv={}
    for row in matrix:
        row=list(row)
        for i in range(len(row)):
            if not row[i]:continue
            if i not in piv:
                piv[i]=row
                break
            a,b=piv[i][i],row[i]
            row=[a*j-b*k for j,k in zip(row,piv[i])]
            g=gcd(*row)
            if g>1:row=[u//g for u in row]
    return len(piv)

def table():
    # The four one-coordinate designated requests for B=2.
    # An explicit radix code is used only for this constant example.
    h=4
    coeff=2**h*factorial(h)
    radix=2*h*coeff+1
    tag=[radix**i for i in range(7)]
    unit=radix**7
    A=[]
    out=[]
    plain=[]
    for a,z in product(range(2),repeat=2):
        row=tuple(int(i in {a,2+a+z,5+z}) for i in range(7))
        A.append(row)
        y=(13000+2*(z-a)**2)*unit
        out.append(y+sum(v*t for v,t in zip(row,tag)))
        plain.append(y)
    assert rank(A)==4
    return A,out,plain

def sums():
    A,out,plain=table()
    counts=Counter()
    for s in (2,3,4):
        rows=[tuple((i==a)+(i==b) for i in range(s))
              for a,b in combinations_with_replacement(range(s),2)]
        cases=bad=0
        for H in product(rows, repeat=len(out)):
            r=rank(H)
            if r<len(out):
                assert rank([x+(y,) for x,y in zip(H,out)])>r
                if rank([x+(y,) for x,y in zip(H,plain)])==r:bad+=1
            cases+=1
        assert bad>0
        print('sum patterns, cells, rank failures without tags, with tags',cases,s,bad,0)
        counts['sum patterns']+=cases
    return counts

def local():
    # A table of four sums on a cycle needs its fourth condition.
    H=[(1,1,0,0),(0,1,1,0),(0,0,1,1),(1,0,0,1)]
    A=table()[0]
    for i in range(4):
        sub=H[:i]+H[i+1:]
        assert rank(sub)==3
    assert rank(H)==3 and rank([x+y for x,y in zip(H,A)])==4
    # With two free cells u,v, the outputs u^2,uv,v^2 necessarily satisfy
    # an exceptional polynomial. Check the complete grid and the derivative ranks.
    found=singular=0
    for a,b,c in product(range(25),repeat=3):
        if a*c==b*b:found+=1
    assert found<=2*25**2
    for u,v in product(range(-4,5),repeat=2):
        a,b,c=u*u,u*v,v*v
        assert a*c==b*b
        J=[(2*u,0),(v,u),(0,2*v)]
        assert rank(J)==(0 if u==v==0 else 2)
        if rank(J)<3:singular+=1
    print('critical-parameter grid',25**3,'exceptional triples',found,
          'tested singular realizations',singular)

def determinants():
    # Test the minor certificate on larger incidence matrices, with signed edges.
    rng=Random(876105)
    trials=1200
    cnt=0
    for _ in range(trials):
        s=rng.randrange(1,9)
        h=rng.randrange(1,10)
        B=3
        T=3*B
        bound=2**h*factorial(h)*h
        r=2*bound+1
        tags=[r**i for i in range(T)]
        base=r**T
        H=[]; Y=[]; A=[]
        for a,z in rng.sample(list(product(range(B),repeat=2)),h):
            row=tuple(int(i in (a,B+z,2*B+(a+z)%B)) for i in range(T))
            u,v=rng.randrange(s),rng.randrange(s)
            t=rng.choice([-1,1])
            H.append(tuple((i==u)+t*(i==v) for i in range(s)))
            A.append(row)
            Y.append(sum(c*w for c,w in zip(row,tags))+base*rng.randrange(500,1000))
        k=rank(H)
        if rank([x+y for x,y in zip(H,A)])>k:
            cnt+=1
            assert rank([x+(y,) for x,y in zip(H,Y)])>k
    assert cnt>0
    print('signed patterns',trials,'inconsistent vector systems',cnt,'false numerical fits',0)

if __name__=='__main__':
    print('totals',sorted(sums().items()))
    local()
    determinants()
