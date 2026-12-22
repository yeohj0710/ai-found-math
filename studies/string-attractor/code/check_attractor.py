"""End-to-end comparisons with exact enumeration on small inputs and independent box scans."""
import json
from itertools import product
from collections import Counter
from random import Random
from fractions import Fraction as F
from attractor import solve
from check_anchors import all_masks,mask
from anchors import Suffixes

rng=Random(536210)
S=Counter()


def exact(rows,w):
    best=None
    for chosen in range(1<<len(w)):
        if not all(chosen & a for a in rows):
            continue
        a=0
        for j,c in enumerate(w):
            if chosen>>j&1:
                if c is None:
                    break
                a+=c
        else:
            if best is None or a<best:
                best=a
    return best


def verify(text,prices,k=None,strict=False,req=None,examine=False):
    n=len(text)
    w=prices or [1]*n
    k=k or n
    msk=all_masks(text)
    if req is not None:
        targets=[msk[text[a:a+m]] for a,m in req]
        distinct={}
        for a,m in req:
            distinct.setdefault(tuple(text[a:a+m]),(a,m))
        base=list(distinct.values())
    else:
        targets=[v for x,v in msk.items() if (len(x)==k if strict else len(x)<=k)]
        base=list(Suffixes(text).requests(k,strict))
    inputs=[msk[text[a:a+m]] for a,m in base]
    allowed=sum(1<<p for p in range(n) if w[p] is not None)
    possible=all(a & allowed for a in targets)
    best=None
    if n<=11:
        best=exact(targets,w)
        assert possible==(best is not None)
        S["exact"]+=1
    def audit(p,seen,W,gains,broadcast):
        assert seen=={i for i,x in enumerate(inputs) if W[i] and x>>p&1}
        for j,g in enumerate(gains):
            if w[j] is None:
                continue
            actual=sum(v for v,x in zip(W,inputs) if x>>j&1)
            assert actual<=g<=256*actual
            if w[j]:
                assert g*w[p]<=gains[p]*w[j]
        S["ticket_audits"]+=1
    def trace(key,events,box,starts,first,ids):
        triple=box[0]
        line=sorted((y,x,d,p) for x,y,d,p in events
                    if all(l<=v<r for v,(l,r) in zip((x,y,d),triple)))
        row=[]
        cap=(n+1).bit_length()
        seen=set()
        for y,x,d,p in line:
            for j in range(starts[p],starts[p+1]):
                row.append((y,x,d,p,j))
                seen.add(j)
                if len(seen)>=cap:
                    break
            if len(seen)>=cap:
                break
        assert first==row and ids==tuple(sorted(seen))
        S['ordered_certificates']+=1
    try:
        ans=solve(text,prices,k,strict,req,check=audit if examine else None,trace=trace if examine else None)
    except ValueError as exc:
        assert not possible and 'no allowed position' in str(exc), (text,prices,k,exc)
        S["infeasible"]+=1
        return
    assert possible
    chosen=sum(1<<i for i in ans.positions)
    assert all(a&chosen for a in targets)
    assert all(any(a&chosen==1<<i for a in targets) for i in ans.positions)
    assert ans.cost==sum(w[i] for i in ans.positions)
    prepaid=sum(1<<i for i,v in enumerate(w) if v==0)
    r=4*ans.counts['q']
    ticketpos=[p for p,x in enumerate(ans.tickets) for _ in range(x)]
    for a in inputs:
        if a&prepaid:
            continue
        assert sum(cnt for i,cnt in enumerate(ans.tickets) if (a>>i)&1)>=r
        assert any(all(a>>ticketpos[u]&1 for u in row) for row in ans.certificates)
    assert sum(ans.tickets)<=len(inputs)*r
    if best is not None:
        assert ans.cost>=best
        if not best:
            assert not ans.cost
        if best==ans.cost:
            S["optimal_instances"]+=1
        else:
            S['nonoptimal']+=1
            S['max_ratio_x1000_ceil']=max(S['max_ratio_x1000_ceil'],-((-1000*ans.cost)//best))
    S["outputs"]+=1
    S["with_greedy"]+=ans.counts.get("greedy_positions",0)>0
    S["pruned"]+=ans.counts["before_pruning"]-len(ans.positions)
    S["all_rows"]+=len(targets)


def main():
    assert solve(b"").cost==0
    repeated=[(0,3),(2,3)]*5000+[(1,2)]
    expected=solve(b"ababa",requested=[(0,3),(1,2)])
    assert expected.requests==[(0,3),(1,2)]
    assert solve(b"ababa",requested=iter(repeated))==expected
    assert solve(b"ababa",requested=[(0,1),(0,2)]).counts['rows']==2
    try:
        solve(b"ababa",requested=repeated+[(4,2)])
    except ValueError as exc:
        assert str(exc)=="Out-of-bounds request"
    else:
        raise AssertionError("invalid request accepted")
    for n in range(1,8):
        for i,bits in enumerate(product((0,1),repeat=n)):
            t=bytes(bits)
            verify(t,None,examine=(i%17==0))
            verify(t,[rng.choice([0,1,2,4,None]) for _ in t],rng.randrange(1,n+1),bool(i%2))
            verify(t,[F(rng.randrange(1,20),rng.randrange(1,5)) for _ in t],examine=(i%23==0))
    for n in (5,8,10,11):
        for z in range(22):
            t=bytes(rng.randrange(3) for i in range(n))
            req=[]
            for _ in range(rng.randrange(1,2*n)):
                i=rng.randrange(n)
                req.append((i,rng.randrange(1,n-i+1)))
            verify(t,[rng.choice([0,1,5,9,100,None]) for _ in t],req=req)
    for p in [1,2,5,9,24]:
        t=bytes([1]+[0]*(p-1))*((67+p)//p)
        verify(t,None,examine=p<=2)
        verify(t,[rng.randrange(1,40) for _ in t],33,True)
        v=bytearray(t)
        v[len(t)//2]=2
        verify(bytes(v),[rng.choice([0,1,9,128]) for _ in t])
    for n in (21,35,64,99):
        t=bytes(rng.randrange(3) for j in range(n))
        req=[]
        for a in range(0,n-15):
            req.append((a,rng.randrange(16,n-a+1)))
        verify(t,[rng.choice([1,2,9,2**54]) for j in range(n)],req=req,examine=n<=35)
    print(json.dumps(dict(S),sort_keys=True))

if __name__=='__main__':
    main()
