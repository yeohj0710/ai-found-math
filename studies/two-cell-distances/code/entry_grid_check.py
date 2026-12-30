"""Direct check of the directed region, including a failed weaker test.
The grid has one coordinate. The alphabet and bulk size can be varied
independently here to test the local argument at small sizes.
"""
from collections import defaultdict, Counter
from heapq import heappop, heappush
from random import Random
from itertools import product
INF=10**40
UNIT=10**12
STEP=10**6

def solve(B,copies,width,seed):
    g=defaultdict(dict)
    depth={}
    rng=Random(seed)
    marks={}
    def vertex(d):
        v=len(depth)
        depth[v]=d
        g[v]
        return v
    def link(u,v,delta=0,tag=None):
        assert depth[u]+1==depth[v] and v not in g[u]
        g[u][v]=STEP*(1+delta**2)+rng.randint(0,700)
        if tag is not None:marks[u,v]=tag
    def tree(x,count,reverse=False):
        assert count and not count&(count-1)
        ll=[x]
        while len(ll)<count:
            nxt=[]
            for v in ll:
                for _ in range(2):
                    w=vertex(depth[v]+(-1 if reverse else 1))
                    if reverse:link(w,v)
                    else:link(v,w)
                    nxt.append(w)
            ll=nxt
        return ll
    root=vertex(0)
    ports=tree(root,B)
    enter=[tree(p,copies) for p in ports]
    bulk={}
    tagged={}
    middle={}
    terminal={}
    for t in range(copies):
        layer={2*i:enter[i][t] for i in range(B)}
        for j in range(3):
            after={}
            for v,u in layer.items():
                a=vertex(depth[u]+1)
                link(u,a,tag=(t,j,v))
                tagged[t,j,v]=u,a
                after[v]=a
            if j==2:
                for v,u in after.items():
                    terminal[t,v//2]=u
                    start=len(depth)
                    tree(u,width)
                    for x in [u,*range(start,len(depth))]:
                        bulk[x]=t,v//2
                break
            # Prune the rows corresponding to forbidden initial/final states.
            # The two trees keep their original 2B leaves until reachability.
            w=2*B
            span=2*(w.bit_length()-1)+1
            d=depth[next(iter(after.values()))]+span
            layer={i:vertex(d) for i in range(0,w,1 if j==0 else 2)}
            if j==0:
                for i,u in layer.items():middle[t,i]=u
            out={i:tree(x,w) for i,x in after.items()}
            inc={i:tree(x,w,True) for i,x in layer.items()}
            for a,z in product(after,layer):
                link(out[a][z],inc[z][a],z-a)
    reverse=defaultdict(set)
    for u in g:
        for v in g[u]:reverse[v].add(u)
    def flood(start,adj):
        reached=set(start)
        queue=sorted(reached)
        for u in queue:
            for v in adj[u]:
                if v not in reached:
                    reached.add(v)
                    queue.append(v)
        return reached
    live=flood([root],g)&flood(bulk,reverse)
    assert set(bulk)<=live
    f={u:{v:c for v,c in g[u].items() if v in live} for u in live}
    a={u:dict(row) for u,row in f.items()}
    # Add every reverse step of length two.
    for u in f:
        for v in f[u]:
            for z in f[v]:a[z][u]=UNIT
    tri=set()
    for u in f:
        for v in f[u]:
            for z in f[v]:
                assert a[z][u]==UNIT
                tri.update((u,v,z))
    assert tri==live and flood([next(iter(bulk))],a)==live
    K=copies*B*width
    assert len(live)-len(bulk)<K/16
    assert len(bulk)>=K and len(bulk)<4*K
    layers=sorted(live,key=lambda x:depth[x])
    # A forward dynamic program with a direct-offer ceiling at each head.
    def forward(s,price,offers):
        val={s:price}
        for v in layers:
            if v not in val:continue
            for z,c in f[v].items():
                new=val[v]+c
                if new<=offers.get(z,INF) and new<val.get(z,INF):
                    val[z]=new
        return val
    chosen=set()
    counter=Counter()
    mid0={t:forward(middle[t,0],0,{}) for t in range(copies)}
    for q in range(B):
        offers={ports[j]:UNIT+(1<<(4*j))*UNIT//16 for j in range(q,B)}
        # Unrestricted shortest arrival, including all reverse steps.
        val=dict(offers)
        prev={}
        heap=[]
        for u,c in offers.items():heappush(heap,(c,u))
        while heap:
            cost,v=heappop(heap)
            if val[v]!=cost:continue
            for u,c in a[v].items():
                if cost+c<val.get(u,INF):
                    val[u]=cost+c
                    prev[u]=v
                    heappush(heap,(val[u],u))
        assert len(val)==len(live)
        # Synchronous truncation by the exact arc count, the crossing counts as one.
        h=32*K.bit_length()
        assert h<=K//2
        best=dict(offers)
        frontier=best.copy()
        for _ in range(1,h):
            nxt={}
            for v,c in frontier.items():
                for u,w in a[v].items():
                    if c+w<best.get(u,INF):
                        best[u]=c+w
                        nxt[u]=c+w
            frontier=nxt
            if not nxt:break
        cheap=forward(ports[q],offers[ports[q]],offers)
        for v,(t,z) in bulk.items():
            assert val[v]==cheap[v]==best[v]
            assert val[v]-offers[ports[q]]<UNIT//32
            counter['optimal_bulk']+=1
            # The same middle zero works for all entries under the prefix-only test.
            forced=cheap[middle[t,0]]+mid0[t][v]
            assert forced>=cheap[v]
            assert (forced==cheap[v])==(q+z==0)
            counter['strictly_worse_prefix_only']+=int(forced>cheap[v])
        for (t,z),u in terminal.items():
            tags=[]
            steps=1
            while u in prev:
                p=prev[u]
                assert depth[p]+1==depth[u]
                assert val[p]==cheap[p]==best[p]
                if (p,u) in marks:tags.append(marks[p,u])
                u=p
                steps+=1
            assert steps+width.bit_length()-1<=h
            assert u==ports[q]
            assert tags[::-1]==[(t,0,2*q),(t,1,q+z),(t,2,2*z)]
            for i,j in [(0,1),(0,2),(1,2)]:
                pair=tags[i],tags[j]
                assert pair not in chosen
                chosen.add(pair)
            counter['terminal_optima']+=1
    print('alphabet, copies, bulk width, seed',B,copies,width,seed,
          'region',len(live),'outdegree',max(map(len,a.values())),sorted(counter.items()))
    return counter
if __name__=='__main__':
    data=Counter()
    for config in [(2,1,1024,3207),(2,2,1024,778),(4,1,2048,1553),
                   (4,2,2048,8312),(8,1,4096,800)]:
        data+=solve(*config)
    print('totals',sorted(data.items()))
