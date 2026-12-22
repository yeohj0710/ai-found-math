"""Pieces shorter than every locality radius of their band (Section 17).

In a band starting at level i > 0 a kept piece [z,a] can satisfy a-z < r_i.
No level of the band then transfers a, and a need not be a prepared cut.
The piece is written with fine symbols, at most 63 by density.

The sources reach far beyond the matched names, so z lies away from both ends.
The pieces are requested directly. The assembled outputs are decoded as well.
"""

from collections import Counter
import json
from random import Random

from check_reduction import decode
from generator import Selected,Source,grouped
from reduction import Hierarchy,Limits,height

rng=Random(77)
stats=Counter()


def wide(band,bodies):
    """Use both full matches of every body, inside sources of maximum length."""
    H=band.H
    c=band.lim.c
    selected=[]
    uses={}
    matches={}
    for key,(x,y) in bodies.items():
        for flip in (0,1):
            f=(H.rev if flip else H.layers)[band.a]
            n=len(f.a)
            z,end=(n-y,n-x) if flip else (x,y)
            start=z-c
            while start and f.c[end]-f.c[start-1]<=3*band.cap:
                start-=1
            # The body starts c symbols after a coarse cut.
            uses[flip,key]=(len(selected),(z,z-c,band.hi))
            selected.append(Source(flip,start,end,{}))
        matches[key]=(len(key),len(key))
    return selected,uses,matches


def short_pieces(M):
    f=M.f
    B=M.B
    for start in M.layers[B.b].c:
        if not M.U<start<M.E:
            continue
        z=f.ids[start]
        selected=Selected(M,(z,z,B.hi))
        k=1
        while f.c[z+k]<=M.E and f.c[z+k]-start<M.H.rad[B.lo]:
            assert k<=63
            selected.take(k)
            stats["pieces"]+=1
            stats["ends_not_prepared"]+=int(f.c[z+k] not in M.ids)
            stats["most_symbols"]=max(stats["most_symbols"],k)
            k+=1
            if z+k==len(f.c):
                break


def main():
    for _ in range(12):
        b=rng.choice((11,12))
        s=1.5**b
        T=b""
        while len(T)<9*s*s:
            T+=bytes(rng.randrange(6) for _ in range(int(rng.uniform(2,14)*s)))
            T+=bytes([rng.randrange(6,9)])*int(rng.uniform(s*s/3,s*s))
        run=bool(rng.randrange(2))
        H=Hierarchy(T,height(len(T),b),rng.choice(("random","sorted","reverse")))
        out,G,bands=grouped(H,b,Limits(3,3,3),run,wide)
        decode(out,T,run)
        stats["outputs"]+=1
        for B in bands:
            if B.lo:
                for M in B.cores[:4]:
                    short_pieces(M)
        stats["written_literally"]+=G.stats["short_start"]
    assert stats["ends_not_prepared"]==stats["written_literally"]>0
    print(json.dumps(stats,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
