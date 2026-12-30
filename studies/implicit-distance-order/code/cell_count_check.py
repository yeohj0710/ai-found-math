"""Check the finite geometric bookkeeping. No asymptotic parameter threshold is asserted."""
from itertools import product
from random import Random
from bisect import bisect_left,bisect_right
def geometry(a,step,tiles,supertiles,choices,spacing):
    # A marked tile gets at least one cut displaced by at most a small tile.
    R=step*tiles
    assert step%spacing==0 and tiles%supertiles==0
    cut={j:a+j*step+delta for j,delta in enumerate(choices) if delta is not None}
    assert all(-step<=delta<2*step for delta in choices if delta!=None)
    L=tiles//supertiles
    skips=0;held=0;positions=0
    xs=list(range(a,a+R,spacing))
    for b in range(supertiles):
        ids=[j for j in range(b*L,(b+1)*L) if j in cut]
        skips+=min(6,len(ids))
        for i in range(3,len(ids)-3):
            held+=1
            j=ids[i]
            low=cut[ids[i-2]]
            high=cut[ids[i+2]]
            assert low<=a+j*step-1 and high>=a+(j+1)*step
            assert a+b*L*step<=low<high<a+(b+1)*L*step
            # All mobiles in this tile compare the same way. Another assignment
            # has to stay between the two cuts with a one-position ambiguity.
            qmax=bisect_left(xs,high)-bisect_left(xs,low-1)
            assert qmax<=L*(step//spacing)+1
            left=bisect_left(xs,a+j*step)
            right=bisect_left(xs,a+(j+1)*step)
            assert right-left==step//spacing
            positions+=right-left
    assert held+skips==len(cut) and skips<=6*supertiles
    return held,positions

def run():
    rng=Random(82761)
    runs=0;holds=0;pos=0
    for choices in product([None,-8,0,15],repeat=8):
        h,u=geometry(19,8,len(choices),1,choices,2)
        runs+=1;holds+=h;pos+=u
    for a in range(600):
        t=1<<rng.randint(5,10);step=1<<rng.randint(2,5)
        b=1<<rng.randint(0,3)
        ds=[rng.choice([None,-step,2*step-1,rng.randrange(0,step)]) for _ in range(t)]
        h,u=geometry(500+a,step,t,b,ds,rng.choice([1,2,4]))
        runs+=1;holds+=h;pos+=u
    print('tilings',runs,'bracketed tiles',holds,'positions',pos)
    tests=0
    for q in range(1,12):
        for b in list(range(1,1025))+[2**i+delta for i in range(10,31) for delta in (-1,0,1)]:
            assert sum(min(1<<i,b) for i in range(50) if (1<<i)<=b*2**(q+1))<=(q+3)*b
            tests+=1
    print('geometric sums',tests)
if __name__=='__main__':run()
