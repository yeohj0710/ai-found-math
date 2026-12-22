"""Exercise permutation induction, shortcut packing, and reconstructed schemes."""
from balance import balance,contour,cycles,longest
from itertools import permutations,product
from random import Random
from collections import Counter
rng=Random(65432)
stats=Counter()

def test(p,roots=None,sizes=None):
    n=len(p)
    word=[None]*n
    if roots is None: roots=set()
    for i,c in enumerate(cycles(p)):
        if not roots.intersection(c): roots.add(rng.choice(c))
        for x in c: word[x]=i
    B=rng.choice([2,3,4,5,7,10])
    widths=[n]
    while widths[-1]>1:
        widths.append(max(1,(widths[-1]+B-1)//B))
    if n<=8: widths=[n,1] if n>=2 else [1]
    if sizes: widths=sizes
    for fast in ([False,True] if n>8 else [False]):
        t,d=balance(word,p,roots,widths,fast=fast,stats=stats)
        # independent decoding by propagation
        f=[None]*n
        for j,l,s in t:
            if s is None: f[j]=word[j]
        for step in range(max(d)):
            old=f.copy()
            for j,l,s in t:
                if s is not None:
                    f[j:j+l]=old[s:s+l]
        assert f==word
        stats['queries']+=n
        stats['descriptions']+=1
        stats['output_phrases']+=len(t)
    stats['permutations']+=1

def random_pieces(n,b):
    starts=[0]+sorted(rng.sample(range(1,n),b-1))+[n]
    parts=[list(range(i,j)) for i,j in zip(starts,starts[1:])]
    rng.shuffle(parts)
    return sum(parts,[])

if __name__=='__main__':
    for n in range(1,11):
        for a in product(range(2),repeat=n):
            for r in range(1,n+1):
                def by_p(p):
                    return next((i for i in range(p,n) if a[i-p]!=a[i]),n)
                assert longest(a,r)==max((by_p(p),p) for p in range(1,r+1))
                stats['period_tests']+=1
    for n in range(1,9):
        for p in permutations(range(n)): test(p)
    for n in (13,61,139,431,1001,4093):
        for i in range(55):
            test(random_pieces(n,rng.randint(2,min(n,12))))
        for s in (1,2,n//2,int(n*0.618),n-1):
            test([(i+s)%n for i in range(n)])
        for i in range(8):
            lengths=[0]+sorted(rng.sample(range(1,n),min(n-1,6)))+[n]
            ph=[]
            for a,b in zip(lengths,lengths[1:]):
                if not a: ph.extend((i,1,None) for i in range(a,min(b,1)))
                if not a and b>1: ph.append((1,b-1,0))
                if a: ph.append((a,b-a,rng.randrange(a)))
            test(*contour(n,ph))
    # Tall towers, with several orbits offset from one another.
    for r in (1,3,7,16):
        for bands in (11,20,37):
            w=r+1
            d=w*42
            n=bands*d
            # choose a nonmonotone order on row blocks to force separated cuts
            order=[0]+rng.sample(range(1,bands),bands-1)
            p=[None]*n
            for j,b in enumerate(order):
                nxt=order[(j+1)%bands]
                for off in range(d):
                    p[b*d+off]=nxt*d+(off+w*(nxt==0))%d
            test(p,set(range(w)),[n,d,r])
    print(dict(stats))
    assert all(stats[k]>0 for k in ('periodic_steps','induced_steps','centers'))
