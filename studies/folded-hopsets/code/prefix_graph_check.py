"""Build unweighted two-sweep graphs and verify distances by breadth-first search."""
from itertools import product
from collections import deque,Counter
from random import Random

def check(d,B,seed):
    rng=Random(seed)
    W=2*B
    assert W&(W-1)==0
    h=W.bit_length()-1
    H=2*d*(2*h+2)+1
    Q=B*B
    sigma=d*Q+1
    # A small sufficient separation for these explicit unit subdivisions.
    C=1+2*d*(sigma*(W-1)**2+Q-1)+(2*d+1)*(2*h+1)
    assert C<64*d*d*Q*W**2
    coords=list(product(range(W),repeat=d))
    terminals=list(product(range(B),repeat=d))
    g=[]
    tags={}
    deltas={}
    def add():
        g.append([])
        return len(g)-1
    def join(x,y):
        assert x!=y and x not in g[y]
        g[x].append(y)
        g[y].append(x)
    def edge(x,y,delta=None,tag=None):
        bump=0
        if tag is not None:
            assert tag not in deltas
            bump=deltas[tag]=rng.randrange(Q)
        length=1 if delta is None else C+sigma*delta**2+bump
        for i in range(length-1):
            u=add()
            if i==0 and tag is not None:tags[u]=tag
            join(x,u)
            x=u
        join(x,y)
    def tree(x):
        level=[x]
        for _ in range(h):
            new=[]
            for p in level:
                for _ in range(2):
                    v=add()
                    edge(p,v)
                    new.append(v)
            level=new
        return level
    state={}
    for s in range(2*d+1):
        for v in coords:
            a,b=add(),add()
            state[s,v]=(a,b)
            edge(a,b)
    for s in range(2*d):
        i=s if s<d else 2*d-1-s
        out={v:tree(state[s,v][1]) for v in coords}
        inc={v:tree(state[s+1,v][0]) for v in coords}
        for v in coords:
            for new in range(W):
                w=v[:i]+(new,)+v[i+1:]
                tag=(s,v,new) if s<d else None
                edge(out[v][new],inc[w][v[i]],new-v[i],tag)
    assert len(tags)==d*W**(d+1)
    assert max(map(len,g))==3
    def terminal(a,side):
        return state[side*2*d,tuple(2*x for x in a)][side]
    # Add a tail at an unused initial root.
    root=state[0,(1,)*d][0]
    for _ in range(29):
        v=add()
        join(root,v)
        root=v
    assert max(map(len,g))==3
    mat={}
    for a in terminals:
        start=terminal(a,0)
        dist=[-1]*len(g)
        prev=[-1]*len(g)
        ways=[0]*len(g)
        dist[start]=0
        ways[start]=1
        q=deque([start])
        while q:
            u=q.popleft()
            for v in g[u]:
                if dist[v]==-1:
                    dist[v]=dist[u]+1
                    prev[v]=u
                    q.append(v)
                if dist[v]==dist[u]+1:
                    ways[v]=min(2,ways[v]+ways[u])
        assert min(dist)==0
        for z in terminals:
            target=terminal(z,1)
            nominal=2*d*C+(H-2*d)+2*sigma*sum((x-y)**2 for x,y in zip(a,z))
            expected=[]
            for i in range(d):
                old=tuple(x+y for x,y in zip(a[:i],z[:i]))+tuple(2*x for x in a[i:])
                expected.append((i,old,a[i]+z[i]))
            assert ways[target]==1
            found=[]
            t=target
            while t!=start:
                if t in tags:found.append(tags[t])
                t=prev[t]
            assert found[::-1]==expected
            assert dist[target]==nominal+sum(deltas[k] for k in found)
            mat[a,z]=nominal,dist[target],expected
    clean=sum(v[0]==v[1] for v in mat.values())
    # Check each rectangular threshold for the realized distance matrix.
    stats=Counter()
    if len(terminals)<=8:
        subs=[[a for i,a in enumerate(terminals) if m>>i&1] for m in range(1,1<<len(terminals))]
        for A in subs:
            for Z in subs:
                rows=[mat[a,z] for a in A for z in Z]
                cap=max(v[1] for v in rows)
                for base,cost,path in rows:
                    if base==cap:
                        assert base==cost and not any(deltas[v] for v in path)
                        stats['nominal_tight']+=1
                for i in range(d):
                    bounds={}
                    for base,cost,path in rows:
                        k=path[i]
                        bounds[k]=max(bounds.get(k,-1),cost-deltas[k])
                    for base,cost,path in rows:
                        if cost==cap:
                            k=path[i]
                            assert cap-bounds[k]==deltas[k]
                            stats['threshold_equalities']+=1
                stats['rectangles']+=1
    return len(g),len(mat),clean,stats

if __name__=='__main__':
    total=Counter()
    for d,B,seed in [(1,2,21009),(2,2,72),(2,2,362),(1,4,121),(2,2,8881)]:
        nv,np,free,stats=check(d,B,seed)
        print('d,B,seed',d,B,seed,'nodes',nv,'routes',np,'unchanged',free)
        total.update(stats)
        total.update(routes=np,unchanged=free)
    print('all',sorted(total.items()))
