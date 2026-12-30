"""Independent integer-weight check of the sparsified two-sweep graph."""
from itertools import product, combinations
from collections import defaultdict
from heapq import heappop, heappush
from random import Random

def check(d, seed, pad):
    rng=Random(seed)
    B=2**d
    W=2*B
    pts=list(product(range(W),repeat=d))
    J=2*d*(2*(d+1)+2)+1
    g=[]
    edges=[]
    marks={}
    def vertex():
        i=len(g)
        g.append({})
        return i
    base=200*d*W*W
    scale=100*J
    def link(x,y,change=0,mark=None):
        assert x!=y and y not in g[x]
        i=len(edges)
        weight=scale*(base+change**2)+rng.randrange(1,8)
        assert scale*base < weight < 1.01*scale*base
        if mark is not None: marks[i]=mark
        edges.append((x,y))
        g[x][y]=g[y][x]=(weight,i)
    def tree(root):
        layer=[root]
        for _ in range(d+1):
            nxt=[]
            for u in layer:
                for _ in range(2):
                    v=vertex()
                    link(u,v)
                    nxt.append(v)
            layer=nxt
        assert len(layer)==W
        return layer
    state={}
    for stage in range(2*d+1):
        for p in pts:
            x,y=vertex(),vertex()
            link(x,y,mark=(stage,p) if stage%d==0 else None)
            state[stage,p]=(x,y)
    for stage in range(2*d):
        j=stage%d
        out={p:tree(state[stage,p][1]) for p in pts}
        inc={p:tree(state[stage+1,p][0]) for p in pts}
        for p in pts:
            for t in range(W):
                q=p[:j]+(t,)+p[j+1:]
                link(out[p][t],inc[q][p[j]],p[j]-t)
    pre=len(g)
    assert max(map(len,g))<=3
    for u,v in list(edges):
        x=vertex()
        link(x,u)
        link(x,v)
    u,v=edges[-1]
    for _ in range(pad):
        x=vertex()
        link(u,x)
        link(v,x)
        u,v=v,x
    assert len(g)-pad<=64*d*W**(d+1)
    assert max(map(len,g))<=8
    assert all(g[u].keys() & g[v].keys() for u,v in edges)
    keys=list(product(range(B),repeat=d))
    seen={}
    count=0
    for a in keys:
        ap=tuple(2*x for x in a)
        s=state[0,ap][0]
        dist={s:0}
        ways={s:1}
        prev={}
        heap=[(0,s)]
        while heap:
            cost,u=heappop(heap)
            if cost!=dist[u]: continue
            for v,(w,i) in g[u].items():
                new=cost+w
                if v not in dist or new<dist[v]:
                    ways[v]=ways[u]
                    dist[v]=new
                    prev[v]=(u,i)
                    heappush(heap,(new,v))
                elif new==dist[v]:
                    ways[v]+=ways[u]
        assert len(dist)==len(g)
        for z in keys:
            zp=tuple(2*x for x in z)
            q=tuple(x+y for x,y in zip(a,z))
            end=state[2*d,zp][1]
            assert ways[end]==1
            path=[]
            while end!=s:
                end,i=prev[end]
                path.append(i)
            assert len(path)==J
            triple=[marks[i] for i in reversed(path) if i in marks]
            assert triple==[(0,ap),(d,q),(2*d,zp)]
            for pair in combinations(triple,2):
                assert pair not in seen
                seen[pair]=(a,z)
            count+=1
    assert count==B**(2*d) and len(seen)==3*count
    return pre,len(g),len(edges),count,len(seen)

if __name__=='__main__':
    total=pairs=0
    for d in (1,2):
        for seed,pad in [(8721,0),(58013,37),(917,4)]:
            row=check(d,seed,pad)
            print('d',d,'seed',seed,'base vertices, final vertices, edges, paths, tag pairs',*row)
            total+=row[-2]
            pairs+=row[-1]
    print('verified',total,'terminal paths and',pairs,'identifying pairs')
