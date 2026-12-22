"""Independent bounded search. No side sum, chain, orientation-pattern or product-bound theorem."""
from functools import lru_cache
from math import isqrt
import sys
if not __debug__:
    sys.exit("Enable assertions.")

def candidates(w,n,threshold):
    # List all integer side multisets that can reach the test value even ignoring positions.
    def enum(area,k,mx,value,seq):
        if k==0:
            if value>=threshold:
                yield seq
            return
        if min(area,k*mx*mx)**k * value**2 < k**k * threshold**2:
            return
        for t in range(min(mx,isqrt(area-k+1)),0,-1):
            yield from enum(area-t*t,k-1,t,value*t,seq+(t,))
    yield from enum(w*w,n,w,1,())

def placements(w,sides):
    dims=sorted(set(sides), reverse=True)
    counts=tuple(sides.count(d) for d in dims)
    @lru_cache(None)
    def waste(c):
        mask=1
        for t,k in zip(dims,c):
            for _ in range(k):
                mask|=mask<<t
        return [x+1-(mask&((2<<x)-1)).bit_length() for x in range(w+1)]
    @lru_cache(maxsize=120000)
    def search(h,c,g):
        if not any(c):return 1
        # Each remaining vertical or horizontal interval must contain at least the
        # leftover of its best subset sum in uncovered cells. Count those cells once.
        need=waste(c)
        if sum(need[w-t] for t in h)>g:return 0
        y=min(h)
        used=0
        heights=sorted(set(h+(w,)))
        for low,high in zip(heights,heights[1:]):
            span=0
            for t in h+(w,):
                if t<=low:
                    span+=1
                elif span:
                    used+=(high-low)*need[span]
                    span=0
            if used>g:return 0
        i=h.index(y)
        length=1
        while i+length<w and h[i+length]==y:
            length+=1
        total=0
        if g:
            total=search(h[:i]+(y+1,)+h[i+1:],c,g-1)
        for z,t in enumerate(dims):
            if c[z] and t<=length and y+t<=w:
                total+=search(h[:i]+(y+t,)*t+h[i+t:],c[:z]+(c[z]-1,)+c[z+1:],g)
        return total
    ans=search((0,)*w,counts,w*w-sum(x*x for x in sides))
    budget=search.cache_info().misses
    search.cache_clear()
    return ans,budget

def verify(w,n,cut,sol,targets):
    checked=0
    states=0
    good={}
    for sides in candidates(w,n,cut):
        checked+=1
        cnt,used=placements(w,sides)
        states+=used
        if cnt:good[sides]=cnt
    assert good=={targets:sol},good
    print('grid',w,'n',n,'multisets',checked,'states',states,'solutions',sol)

if __name__=='__main__':
    verify(6,5,3**2*2**3,52,(3,3,2,2,2))
    verify(6,6,4*2**5,4,(4,2,2,2,2,2))
    verify(12,10,4**6*3**4,380,(4,)*6+(3,)*4)
    for m in range(3,9):
        x,y=(m-1)**2,2*m+1
        verify(m*m-1,m*m+2,m**x*(m-1)**y,4*(m-1),(m,)*x+(m-1,)*y)
