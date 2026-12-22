"""End-to-end checks on input BMSs. Also test bottom chunking explicitly."""
from random import Random
from collections import Counter
from demo import rotation,solve,unfold,strategies,dictionary
from balance import balance,contour,validate,compress

def replay(text,phrases,h):
    # Reconstruct each symbol directly by binary searching the new scheme.
    from bisect import bisect_right
    starts=[x for x,l,s in phrases]
    depth=[]
    for x,c in enumerate(text):
        v=x
        for step in range(h+1):
            i,l,s=phrases[bisect_right(starts,v)-1]
            assert i<=v<i+l
            if s is None:
                assert text[i]==c
                depth.append(step)
                break
            v=s+v-i
        else:
            raise AssertionError((x,c,h))
    return depth

if __name__=='__main__':
    rng=Random(135)
    stats=Counter()
    for n in (2,5,21,61,125,401,1024,2053):
        a,b=rotation(n)
        for cut in (0,n//2,n):
            f=unfold(a,b)
            for i in rng.sample(range(n),cut): f[i]=None
            b2=compress(f)
            for h in (0,1,2,4,9,25,81,170,512,n):
                t,d=solve(a,b2,h)
                assert replay(a,t,h)==d
                stats['solves']+=1
                stats['lookups']+=n
            for ws,fast,extra,base in strategies(n,len(b2),8,2):
                if not extra: continue
                p,R=contour(n,b2)
                t,_=balance(a,p,R,ws,fast)
                f=unfold(a,t)
                dictionary(a,f,base)
                assert replay(a,compress(f),8)==validate(a,f)
                stats['dictionary_cases']+=1
    print(dict(stats))
    assert stats['dictionary_cases']
