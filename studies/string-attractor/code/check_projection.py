"""Exhaustive projections and two independent ways of charging shallow color sets."""
from collections import Counter,defaultdict
from itertools import product
from random import Random
import json

R=Random(16379)
stats=Counter()


def windows(word,q):
    s=set()
    for i in range(len(word)):
        prefix=set()
        for p in word[i:]:
            prefix.add(p)
            if len(prefix)>q:
                break
            if len(prefix)==q:
                s.add(frozenset(prefix))
                break
    return s


def single_slot():
    for size in range(1,8):
        for w in product(range(3),repeat=size):
            for q in range(1,4):
                full=windows(w,q)
                for j in range(size):
                    other=windows(w[:j]+w[j+1:],q)
                    # The stronger q+1 bound is valid here, though the proof only needs (q+1)^2.
                    assert len(full-other)<=(q+1)**2
                    assert len(other-full)<=(q+1)**2
                    stats["insert_delete"]+=1


def exact_windows(parent,segments,q):
    rows=[[] for p in parent]
    for order,p,start,end in segments:
        u=end
        while True:
            rows[u].append((order,p))
            if u==start:
                break
            u=parent[u]
    collection=set()
    for row in rows:
        collection.update(windows([p for _,p in sorted(row)],q))
    return collection


def heavy_paths(parent):
    size=[1]*len(parent)
    chosen={}
    for u in range(len(parent)-1,0,-1):
        p=parent[u]
        size[p]+=size[u]
        if p not in chosen or size[chosen[p]]<size[u]:
            chosen[p]=u
    H=[]
    idx=[None]*len(parent)
    for v in range(len(parent)):
        if v and chosen.get(parent[v])==v:
            continue
        row=[]
        u=v
        while True:
            idx[u]=(len(H),len(row))
            row.append(u)
            if u not in chosen:
                break
            u=chosen[u]
        H.append(row)
    return H,idx


def sweep(parent,segments,q):
    chains,idx=heavy_paths(parent)
    lists=[[[] for i in range(len(row)+1)] for row in chains]
    num=0
    for tag,p,start,end in segments:
        u=end
        parts=0
        while True:
            k,i=idx[u]
            a=idx[start][1] if idx[start][0]==k else 0
            lists[k][a].append((1,tag,p))
            lists[k][i+1].append((-1,tag,p))
            parts+=1
            if idx[start][0]==k:
                break
            u=parent[chains[k][0]]
        assert parts<=len(parent).bit_length()
        num+=parts
    visit=set()
    for arr in lists:
        active={}
        for events in arr:
            for typ,tag,p in events:
                if typ==1:
                    active[tag]=p
                else:
                    assert active.pop(tag)==p
            visit.update(windows([active[j] for j in sorted(active)],q))
        assert not active
    assert len(visit)<=2*(q+1)**2*num
    stats["chain_intervals"]+=num
    return visit


def projection():
    for case in range(220):
        n=R.randrange(4,30)
        total=R.randrange(3,9)
        q=R.randrange(1,min(total,5)+1)
        price=[R.choice([1,2,5,11,10**8]) for _ in range(total)]
        parent=[-1]+[R.randrange(i) for i in range(1,n)]
        segments=[]
        for j in range(R.randrange(6,42)):
            end=start=R.randrange(n)
            while start and R.random()<.7:
                start=parent[start]
            segments.append((j,R.randrange(total),start,end))
        factor=2*(q+1)**2*n.bit_length()
        visited=exact_windows(parent,segments,q)
        assert sweep(parent,segments,q)==visited
        stats["sets"]+=len(visited)
        for mask in range(1<<total):
            keep={i for i in range(total) if mask>>i&1}
            part=[t for t in segments if t[1] in keep]
            exact=exact_windows(parent,part,q)
            assert all(s in exact for s in visited if s<=keep)
            assert len(exact)<=factor*len(part)
            stats["ticket_projections"]+=1
        cost=sum(min(price[p] for p in s) for s in visited)
        levels=sorted({0,*price})
        direct=sum((b-a)*sum(all(price[p]>=b for p in s) for s in visited)
                   for a,b in zip(levels,levels[1:]))
        assert cost==direct
        cap=Counter(p for _,p,_,_ in segments)
        assert cost<=factor*sum(price[p]*v for p,v in cap.items())
        # Alternative proof via sparse elimination. A low-degree color always exists.
        charged=0
        left=set(visited)
        while left:
            degree=Counter(p for s in left for p in s)
            p=min(degree,key=lambda i:degree[i]/cap[i])
            assert degree[p]<=q*factor*cap[p]
            charged+=degree[p]*price[p]
            left={s for s in left if p not in s}
        assert cost<=charged<=q*factor*sum(price[p]*v for p,v in cap.items())
        stats["forests"]+=1


if __name__=="__main__":
    single_slot()
    projection()
    print(json.dumps(dict(stats),sort_keys=True))
