"""Exclude the exceptional case of a five-chain without a sufficiently heavy second chain."""
from fractions import Fraction as Q
from math import prod
def need(ok):
    if not ok:raise ArithmeticError('certificate failure')
def dual(a,b,targets,weights):
    # a = number of shared indices. b = number outside the five-chain.
    n=[a,5-a,b,8-b]
    v=[Q(x,1000) for x in targets]
    L,M,N=[Q(x,100) for x in weights]
    need(min(L,M,N)>=0)
    w=[L+M+N*v[0],L+N*v[1],M+N*v[2],N*v[3]]
    K=L+M+N*(1+sum(m*t*t for m,t in zip(n,v)))/2
    bound=(K/13)**13/prod(y**m for m,y in zip(n,w))
    print(a,b,float(bound))
    need(bound<Q(1,32735000))
def mask(x,y,w):
    return sum(((1<<w)-1)<<(10*(y+i)+x) for i in range(w))
big=[mask(x,y,3) for y in range(8) for x in range(8)]
small=[mask(x,y,2) for y in range(9) for x in range(9)]
counts=[0]*9
def fit(space,n):
    if n==0:return True
    if len(space)<n:return False
    for j,s in enumerate(space):
        if fit([t for t in space[j+1:] if not t&s],n-1):return True
    return False
def walk(occupied,k,start):
    counts[k]+=1
    if k==8:
        need(not fit([s for s in small if not s&occupied],5))
        return
    for j in range(start,len(big)):
        if not occupied&big[j]:walk(occupied|big[j],k+1,j+1)
if __name__=='__main__':
    dual(0,4,[0,200,250,371],[355,218,727])
    dual(1,3,[173,207,276,338],[303,121,875])
    dual(3,2,[174,238,238,337],[210,210,880])
    dual(4,1,[189,245,245,325],[175,175,949])
    walk(0,0,0)
    print(counts)
    need(counts[-1]==37760)
