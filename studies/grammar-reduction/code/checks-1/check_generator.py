"""Check grouped construction, elementary subdivisions and all short ranges."""

from bisect import bisect_left,bisect_right
from collections import Counter
from itertools import product
import json
from random import Random

from check_reduction import decode
from generator import Source,GroupedBand,Selected,Clipper,Subdivision,grouped,compress
from reduction import Builder,Hierarchy,Limits,height,cost

rng=Random(419030)
stats=Counter()


def direct(M):
    """Check all range products on small subdivisions and selected larger ones."""
    S=M.S
    C=M.B.clip
    n=len(S)
    if n<42:
        pairs=[(x,y) for x in range(n) for y in range(x+1,n)]
    else:
        pairs=[tuple(sorted(rng.sample(range(n),2))) for _ in range(400)]
    for x,y in pairs:
        l,r=S[x],S[y]
        seq=M.retrieve(l,r)
        assert len(seq)<=3
        q=rng.randrange(min(4,M.f.ids[r]-M.f.ids[l])+1)
        v=C.join(seq,q,M.flip)
        M.verify(v,M.f.c[M.f.ids[l]+q],r)
        stats["products"]+=1
        stats["three_pieces"]+=int(len(seq)==3)
        stats["trimmed_products"]+=int(bool(q))
    stats["masters"]+=1


def test_full():
    for n in range(1,9):
        for T in product((0,1),repeat=n):
            H=Hierarchy(T,12)
            for b,run in ((2,True),(4,False)):
                out,G,bands=grouped(H,b,Limits(3,3,int(b==2)),run)
                decode(out,T,run)
                stats["outputs"]+=1
                stats.update(G.stats)
                if n<=4:
                    for B in bands:
                        for M in B.cores:
                            direct(M)
    for _ in range(40):
        T=[rng.randrange(4) for _ in range(rng.randrange(18,85))]
        j=rng.randrange(len(T))
        T[j:j+1]=T[j:j+1]*rng.randrange(2,23)
        H=Hierarchy(T,24,policy=rng.choice(("random","sorted","exact")))
        b=rng.randrange(2,9)
        run=bool(rng.randrange(2))
        out,G,bands=grouped(H,b,Limits(4,3,rng.randrange(3)),run)
        decode(out,T,run)
        stats["outputs"]+=1
        stats.update(G.stats)
        for B in bands:
            for M in B.cores[:2]:
                direct(M)
    for T in (b"a",b"abba",b"abcabcd",b"a"*1024,b"xy"*1030):
        for run in (True,False):
            s,b,out=compress(T,run)
            decode(out,T,run)
            assert cost(out)==s
            stats["standard_outputs"]+=1


def both_full(band,bodies):
    """Force simultaneous full matches. Make one name start after a trim."""
    H=band.H
    selected=[]
    uses={}
    matches={}
    for key,(x,y) in bodies.items():
        for flip in (0,1):
            f=(H.rev if flip else H.layers)[band.a]
            n=len(f.a)
            z,end=(n-y,n-x) if flip else (x,y)
            start=max(0,z-band.lim.c)
            if f.c[end]-f.c[start]>3*band.cap:
                start=z
            uses[flip,key]=(len(selected),(z,start,band.lo))
            selected.append(Source(flip,start,end,{}))
        matches[key]=(len(key),len(key))
    return selected,uses,matches


def whole_generators(T,policy,hi,lim,run):
    H=Hierarchy(T,hi,policy)
    G=Builder(run)
    F=H.layers[0]
    B=GroupedBand(H,0,hi,G,{x:-1-x for x in set(T)},lim)
    B.clip=Clipper(G,0)
    assert len(T)<=3*B.cap
    B.refs={0:(0,len(T))}
    B.complete()
    for flip in (0,1):
        M=Subdivision(B,Source(flip,0,len(T),{}))
        direct(M)
        # For many raw cuts, test the near-start transfer even without an
        # overlap. This includes both possibilities for the scale comparison.
        for u in range(hi+1):
            layer=M.layers[2*u]
            choices=[a for a in layer.c[:-1] if u==hi or min(a,len(T)-a)<=H.scale(u,9)]
            for a in choices[:32]:
                for z in (a,min(len(T)-1,a+lim.c)):
                    selected=Selected(M,(z,a,u))
                    for t in range(hi+1):
                        d=M.layers[2*t]
                        j=bisect_right(d.c,z)
                        i=bisect_right(d.c,z+H.scale(t,9))
                        if j>=i:
                            continue
                        for r in {d.c[j],d.c[i-1]}:
                            selected.take(r-z)
                            stats["close_clips"]+=1
    stats.update(G.stats)


def stress():
    cases=[b"x"*3600,b"x"*5000+b"yc"*15+b"t"*130,
           b"ab"*4010,b"yr"*81+b"a"*4350+b"bc"*113,
           bytes(range(235)),b"xy"+b"s"*763+b"zzz",
           b"a"*150+b"bac"*160+b"z"*300,
           bytes(range(237))*5,b"ax"*214+b"q"*131+b"x"+b"q"*673]
    for T in cases:
        for run in (True,False):
            policy=rng.choice(("random","sorted","reverse"))
            band=24
            H=Hierarchy(T,band,policy)
            out,G,bands=grouped(H,band,Limits(3,3,2),run,both_full)
            decode(out,T,run)
            stats["forced"]+=1
            stats.update(G.stats)
    for text in (cases[0],cases[3],cases[5],bytes(rng.randrange(5) for _ in range(1200))):
        whole_generators(text,"random",23,Limits(3,3,4),False)
    for _ in range(9):
        T=bytes(rng.randrange(6) for _ in range(490))
        whole_generators(T,"random",10,Limits(3,3,2),True)
    for k in ("large","mixed"):
        # A fine symbol can be much longer than a later sample scale.
        T=b"0"*530+b"101"*50+b"1"*17+b"01"*77+b"00"*35
        if k=="mixed":
            T=T[:200]+bytes(range(1,125))+T
        H=Hierarchy(T,24,"random")
        out,G,bands=grouped(H,8,Limits(3,3,2),False,both_full)
        decode(out,T,False)
        for B in bands:
            for M in B.cores[:4]:
                direct(M)
        stats.update(G.stats)
    for key in ("huge_ranges","straddlers","products","three_pieces","near_start",
                "bridges","snapped","trimmed_products","greedy","alterations"):
        assert stats[key]>0,key


if __name__=="__main__":
    test_full()
    stress()
    print(json.dumps(dict(sorted(stats.items())),indent=2))
