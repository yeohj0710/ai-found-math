"""Finite example recovered from the interrupted two-branch memo."""
from check import pair
from math import log

def verify(t):
    a=round(t*log(6)/log(1.5))
    m=a+10*t
    # Base: join of a isolated vertices and t disjoint copies of K_10.
    # Its independence polynomial is (1+z)^a + (1+10z)^t - 1.
    coeff=[u+v-w for u,v,w in zip(pair(m,a,1,2),pair(m,t,1,11),pair(m,0,1,1))]
    assert len(coeff)==m+1 and min(coeff)>0
    assert sum(coeff)==3**a*2**(m-a)+12**t*2**(m-t)-2**m
    peaks=[k for k in range(1,m) if coeff[k-1]<coeff[k]>coeff[k+1]]
    assert len(peaks)==2
    k1,k2=peaks
    b=min(range(k1,k2+1),key=coeff.__getitem__)
    height=min(coeff[k1],coeff[k2])
    assert 2*coeff[b]<height
    print('K10 blocks', t, 'isolated',a,'m',m,'peaks',k1,k2,'valley',b,
          'ratio',round(coeff[b]/height,8),'rate',(log(height)-log(coeff[b]))/m)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    for t in (600,1000,1500): verify(t)
