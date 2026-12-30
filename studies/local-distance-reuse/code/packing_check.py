"""Check hidden-tail witness bookkeeping and disjoint interval packing on small orders."""
from random import Random
from collections import Counter,defaultdict
from math import ceil
from itertools import combinations
from bisect import bisect_right
rng=Random(272821)
def sample(ell,H):
    N=2**ell
    out=[]
    for r in range(H):
        h=ell-H-1+r
        S=2**h
        assert S%H==0
        for a in range(0,N,4*S):
            targets=list(range(a+2*S+r,a+3*S,H))
            rng.shuffle(targets)
            for i,j in zip(range(a+r,a+S,H),targets):
                out.append((i,j,h))
    return out

def split(ell,H,k,q,style):
    # Positions 2*i are spine keys and 2*j+1 are hidden leaves in gap j.
    N=2**ell
    pending=[(0,2*N,sample(ell,H))]
    events=Counter()
    wide=[]
    while pending:
        l,r,w=pending.pop()
        if not w:continue
        a=(l+1)//2
        b=(r+1)//2-a
        assert b>=k
        if style==0:
            cuts=[l,l+1,r]
        elif style==1:
            cuts=[l,r-1,r]
        elif style==2:
            cuts=[l,(l+r)//2,r]
        else:
            cuts=[l]+sorted(rng.sample(range(l+1,r),rng.randint(1,min(9,r-l-1))))+[r]
        rest=defaultdict(list)
        for i,j,h in w:
            S=2**h
            assert a<=i and i+S<=j<a+b
            if i<k:
                events['ignored']+=1
                continue
            if i-a<k-2 and rng.randrange(3)!=0:
                assert a>=1 and b>=S and a-1<=j<a+5*S
                events['early']+=1
                wide.append((a,S,h,j))
                continue
            A,B=(bisect_right(cuts,x)-1 for x in (2*i,2*j+1))
            if A==B:
                rest[A].append((i,j,h))
                continue
            t=(cuts[B]+1)//2
            size=(cuts[B+1]+1)//2-t
            assert A<B and t>i and t-1<=j<=t+size-1
            if size==0:assert j==t-1
            if (size<<q)>=S:
                u=min(size,S)
                assert t-1<=j<t+5*u
                events['split-wide']+=1
                wide.append((t,u,h,j))
            else:events['narrow']+=1
        pending.extend((cuts[B],cuts[B+1],ww) for B,ww in rest.items())
    assert sum(events.values())==N//4
    return wide,events

def pack(wide,H,D,q):
    bins=defaultdict(list)
    for a,u,h,j in wide:
        idx=(u.bit_length()-1)//D
        assert idx*D<=h<(idx+1)*D+q
        bins[idx].append((a,u,h,j))
    total=0
    for idx,part in bins.items():
        retained=[]
        cover=defaultdict(list)
        for a,u,h,j in sorted(part,key=lambda x:-x[1]):
            chosen=next(((c,v) for c,v in retained if c<a+u and a<c+v),None)
            if chosen is None:
                chosen=(a,u)
                retained.append(chosen)
                total+=u
            c,v=chosen
            assert v>=u and c-v-1<=j<c+6*v
            cover[chosen].append((h,j))
        for (c,v),lst in cover.items():
            assert len(set(lst))==len(lst)
            ctr=Counter(h for h,j in lst)
            assert len(ctr)<=D+q and max(ctr.values())<=7*v/H+2
            for h,count in ctr.items():
                assert len({j%H for g,j in lst if g==h})==1
    return total

def disjoint_scales():
    acc=0
    for D in range(1,12):
        for K in (2,4,8,16,32,64):
            for j in range(1,15):
                lo=max(2**((j-1)*D),K)
                hi=2**(j*D)+2*K
                # If latest becomes j, then lo <= delta < hi.
                bins=set(range((2*lo).bit_length()-1,(4*hi).bit_length()))
                if hi>lo:
                    assert len({h//D for h in bins})<=6
                    acc+=1
    return acc

if __name__=='__main__':
    events=Counter()
    count=0
    for ell,H in ((7,2),(9,4),(10,4),(12,4),(15,8)):
        for k in (2,3,5,7):
            if k>2**(ell-H-1):continue
            for mode in range(9):
                if mode in (0,1) and ell>=12:continue
                q=rng.randint(1,6)
                w,e=split(ell,H,k,q,mode)
                events.update(e)
                for D in (1,2,3,5,10):
                    pack(w,H,D,q)
                    count+=1
    print('packings',count,'witnesses',dict(events))
    print('port/bin tests',disjoint_scales())
