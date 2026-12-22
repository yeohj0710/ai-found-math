"""Exact finite checks for the two product formulas. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, permutations, product, combinations_with_replacement as lists
from math import comb
from functools import lru_cache
import sys
if not __debug__:
    sys.exit("Enable assertions.")

def ex(m, k):
    if k==1:
        return F(1,m)**(m*m-m)*F(1,m+1)**(m+1)
    return F(m,m*m-1)**((m-1)**2)*F(1,m+1)**(2*m+1)

def public():
    listed = {5:F(1,3**3*2**2),6:F(2,3**6),10:F(1,2**8*3**6),11:F(3**4,2**26),
              17:F(1,5**5*2**24),18:F(2**18,5**18*3**9),26:F(1,6**6*5**20),27:F(5**16,3**27*2**59)}
    for m in range(2,6):
        for k in (1,2):
            assert ex(m,k)==listed[m*m+k]
            print('n',m*m+k,'product',ex(m,k))

def identities():
    for m in range(2,1001):
        h=m+1
        e=F(m,h)
        n=m*m+1
        assert (n+m*m)//2==m*m and (n-h)+h*e==m*m
        assert 1/e==1+F(1,m)
        assert e>F(1,2)
        n+=1
        k=m*m+m+1
        b=F(m,m-1)
        p=2*h-1
        assert 2*k+1==n+h*h and n+m*m==2*(m*m+1) and (m*m+1)*h-m*k==1
        assert p+(n-p)*b==k and p+(n-p)*b*b==h*h
        assert (m-1)*k+p==m*n and m*(p-h)==k-h
        assert n-(h+1)==m*(m-1) and m>=2 and (b*b<=2)==(m>=4)
        a=m-1
        assert (a//2)+1==(m+1)//2
        assert [(u,(m*m-1-m*u)//a) for u in (0,a)]==[(0,h),(a,1)]
        for i in range(1,a):
            assert (m*i)%a!=0
    print('identities 2..1000 OK')

def chains():
    # Enumerate the actual sets of indices, independently of the layer proof.
    for n in (5,6):
        triples=list(combinations(range(n),3))
        for t in permutations(range(n)):
            got=[set((i,j,k)) for i,j,k in triples if t[i]<t[j]<t[k] or t[i]>t[j]>t[k]]
            longer=any(t[i]<t[j]<t[k]<t[l] or t[i]>t[j]>t[k]>t[l] for i,j,k,l in combinations(range(n),4))
            assert got and (n==5 or longer or any(len(u&v)<=1 for u,v in combinations(got,2)))
    # Every possible increasing subsequence system up to size 8.
    tested=0
    for t in permutations(range(8)):
        lo=[]; hi=[0]*8
        for i,v in enumerate(t):
            lo.append(1+max([lo[j] for j in range(i) if t[j]<v] or [0]))
        for i in reversed(range(8)):
            hi[i]=1+max([hi[j] for j in range(i+1,8) if t[j]>t[i]] or [0])
        length=max(lo)
        groups=[[i for i in range(8) if lo[i]==r and r+hi[i]==length+1] for r in range(1,length+1)]
        for end in (0,-1):
            path=[g[end] for g in groups]
            assert all(i<j and t[i]<t[j] for i,j in zip(path,path[1:]))
        tested+=1
    print('chains OK, permutations',tested+840)

def grid(m,j,q):
    v=[1]*(q+1)
    for _ in range(m):
        v=[sum(x*comb(min(u,w)+j,j)*comb(q-max(u,w)+m-1-j,m-1-j) for u,x in enumerate(v)) for w in range(q+1)]
    return sum(v)

def verify_grid():
    for m in range(2,7):
        for q in (1,2,3):
            a=range(q+1)
            stack=list(lists(a,m-1))
            for j in range(m):
                # Enumerate every complete column, without binomial coefficients.
                c={(u,v):sum(all(z<=u and z<=v for z in row[:j]) and all(z>=u and z>=v for z in row[j:]) for row in stack)
                   for u,v in product(a,repeat=2)}
                expected=0
                for xs in product(a,repeat=m+1):
                    w=1
                    for i in range(m):
                        w*=c[xs[i],xs[i+1]]
                    expected+=w
                assert grid(m,j,q)==expected
    for m in (2,3,4,5,8,10,16):
        print(m*m+1,'tiles, total vertices',2*sum(grid(m,j,1) for j in range(m)))

def brute(m,extra):
    # Scan by first unfilled cell. Holes are legal 1x1 markers in the flexible case.
    w=m*(m+1) if extra==1 else m*m-1
    a,b=(m,m+1) if extra==1 else (m-1,m)
    small,large=(m+1,m*(m-1)) if extra==1 else (2*m+1,(m-1)**2)
    holes=w*w-small*a*a-large*b*b
    @lru_cache(maxsize=100000)
    def go(s,l,g,h):
        if s+l==0:
            return 1
        y=min(h)
        i=h.index(y)
        total=0
        if g:
            total=go(s,l,g-1,h[:i]+(y+1,)+h[i+1:])
        for t,k in ((a,s),(b,l)):
            if k and i+t<=w and y+t<=w and all(z==y for z in h[i:i+t]):
                total+=go(s-(t==a),l-(t==b),g,h[:i]+(y+t,)*t+h[i+t:])
        return total
    out=go(small,large,holes,(0,)*w)
    print('grid scan',m*m+extra,'tiles',out,'placements',go.cache_info().misses,'states')
    assert out==(4*(m-1) if extra==2 else 2*sum(grid(m,j,1) for j in range(m)))
    go.cache_clear()

if __name__=='__main__':
    public()
    identities()
    chains()
    verify_grid()
    brute(2,1)
    for m in range(2,7):
        brute(m,2)
    print('OK')
