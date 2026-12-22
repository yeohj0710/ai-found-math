"""Test sparse anchors against direct occurrences. No reference parsing for the expected values."""
import json
from collections import Counter, defaultdict
from itertools import product
from random import Random
from anchors import Suffixes, Scale, families, split_boxes


rng=Random(97111)
stats=Counter()


def all_masks(text):
    d={}
    for a in range(len(text)):
        mask=0
        for b in range(a,len(text)):
            mask |= 1<<b
            w=text[a:b+1]
            d[w]=d.get(w,0)|mask
    return d


def starts(text,w):
    i=text.find(w)
    while i>=0:
        yield i
        i=text.find(w,i+1)


def mask(text,w):
    m=0
    units=(1<<len(w))-1
    for i in starts(text,w):
        m |= units<<i
    return m


def suffixes():
    for n in range(1,9):
        for data in product((0,1),repeat=n):
            t=bytes(data)
            suf=Suffixes(t)
            d=all_masks(t)
            assert suf.order==sorted(range(n),key=lambda i:t[i:])
            for a in range(n):
                for m in range(1,n-a+1):
                    lo,hi=suf.box(a,m)
                    assert sorted(suf.order[lo:hi])==list(starts(t,t[a:a+m]))
                    stats["prefix_boxes"]+=1
            for k in range(1,n+1):
                for strict in (False,True):
                    req=[t[i:i+m] for i,m in suf.requests(k,strict)]
                    assert len(req)==len(set(req))<=2*n
                    for w in d:
                        if (len(w)==k if strict else len(w)<=k):
                            assert any(w.startswith(x) and set(starts(t,w))==set(starts(t,x))
                                       and not d[x]&~d[w] for x in req)
                        else:
                            assert w not in req
                    stats["representative_tests"]+=1


def check_family(t,suf,rev,h,price,req):
    n=len(t)
    z=Scale(suf,h,price)
    if h>=16:
        w,u=z.w,z.u
        for i,d in enumerate(z.period):
            matching=[a for a in range(1,u+1) if t[i:i+w-a]==t[i+a:i+w]]
            assert d==(matching[0] if matching else 0)
            stats["period_windows"]+=1
        for a,e,v,zero in z.runs:
            assert e-a>=w and t[a:e-v]==t[a+v:e]
            assert a==0 or t[a-1]!=t[a-1+v]
            assert e==n or t[e]!=t[e-v]
            assert t[zero:zero+v]==min(t[i:i+v] for i in range(a,a+v))
            stats["maximal_runs"]+=1
    masks=[0]*len(req)
    freq=[Counter() for _ in req]
    for key,P,Q in families(suf,rev,req,price,[True]*n):
        _,kind,side=key
        stats['events']+=len(P)
        A=sum(price[x[3]] for x in P)
        assert A <= (n.bit_length()+1)*512*sum(price)
        def add(pts,boxes):
            for box,i in boxes:
                for x,y,d,p in pts:
                    assert all(l<=k<r for k,(l,r) in zip((x,y,d),box))
                    masks[i]|=1<<p
                    freq[i][p]+=1
        split_boxes(P,Q,add,n)
    offsets={}
    for rid,(a,m) in enumerate(req):
        w=t[a:a+m]
        kind,parts=z.split(a,m)
        stats["query_"+kind]+=1
        assert offsets.setdefault(w,(kind,parts))==(kind,parts)
        assert masks[rid]==mask(t,w),(a,m,w,t,parts,kind)
        B=max(freq[rid].values())
        assert B<=128
        stats["max_multiplicity"]=max(B,stats["max_multiplicity"])
        stats["matched_positions"]+=masks[rid].bit_count()


def run(t,exhaust=False):
    n=len(t)
    suf=Suffixes(t)
    rev=Suffixes(t[::-1])
    price=[rng.choice([1,2,5,10**4]) for i in range(n)]
    h=16
    while h<=n:
        if exhaust:
            req=[(a,m) for m in range(h,min(n+1,2*h)) for a in range(n+1-m)]
        else:
            req=[]
            for _ in range(52):
                m=rng.randrange(h,min(n+1,2*h))
                a=rng.randrange(n+1-m)
                req.append((a,m))
            req.extend([(0,h),(n-h,h)])
        check_family(t,suf,rev,h,price,req)
        h*=2
    stats["large_words"]+=1


def periodic_translates():
    # Directly check all feasible translations of a marker with a synthetic period.
    for h in (16,32,64,128,256,512,1024,2048,4096):
        for v in sorted({1,h//16,max(1,h//16-1),max(1,h//24)}):
            for _ in range(300):
                m=rng.randrange(h,2*h)
                z=rng.randrange(v)
                e=rng.randrange(m,9*h)
                a=rng.randrange(e-m+1)
                p=rng.randrange(a,a+m)
                b=min(p,e-m)
                dest=a+((b-a)//v)*v
                f=dest+(z-dest)%v
                l=dest+m-1-(dest+m-1-z)%v
                assert dest<=p<dest+m<=e and (dest-a)%v==0
                assert abs(f-p)<=v or e-l<=2*v
                stats["use_right_end" if abs(f-p)>v else "use_near"]=stats[
                    "use_right_end" if abs(f-p)>v else "use_near"]+1


def main():
    suffixes()
    periodic_translates()
    for t in (b'a'*35,b'a'*19+b'b'+b'a'*18,b'aba'*13,b'abaaba'+b'a'*30,
              b'aaabbbbaaabbbbaaaaabbbbaaaabbbb',b'aaaaab'*4+b'cc'*8):
        run(t,True)
    for size in (32,60,93,132,231):
        run(b'c'*size)
        for p in (2,3,5,8,17):
            pattern=bytes([4]+[7]*(p-1))
            a=bytearray((pattern*size)[:size])
            run(bytes(a))
            a[size//2]=11
            run(bytes(a))
        for _ in range(3):
            run(bytes(rng.randrange(2) for _ in range(size)))
    print(json.dumps(dict(stats),sort_keys=True))


if __name__=='__main__':
    main()
