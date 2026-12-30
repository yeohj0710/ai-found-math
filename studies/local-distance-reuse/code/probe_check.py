"""Independent small checks of the entry-change construction."""
from collections import defaultdict, deque
from heapq import heappop, heappush
from random import Random
from math import ceil, log2
from itertools import product

INF = float('inf')
rng = Random(77091)

def L(j, D, ell, K):
    return K*((2**min(ell,j*D)+K-1)//K)+j

def instance(ell,k,H,inject_jitter):
    n = 2**ell
    K = 1 << (k-1).bit_length()
    D = ceil(ell/(k//2))
    J = ceil(ell/D)
    # Scale to integral nominal and perturbed edge prices.
    u = 800*k*(2*k+1)*10**9
    keys = {}
    adj = defaultdict(dict)
    par = {}
    def add(a,b,c):
        assert a!=b and b not in adj[a] and c>0, (a,b,c)
        adj[a][b] = c + (rng.randrange(1,1000) if inject_jitter else 0)
        adj[b]
    def tree(a,b,y):
        assert b not in keys
        keys[b]=y
        par[b]=a
        add(a,b,y-keys[a])
    s=-2*n
    keys[s]=0
    for i in range(s+1,n+7):
        tree(i-1,i,(i-s)*u)
        if i>=s+2:
            add(i,i-2,u)
    for rid in range(H):
        h=ell-H-1+rid
        S=1<<h
        assert S%H==0
        for a in range(0,n,4*S):
            dest=list(range(a+2*S+rid,a+3*S,H))
            rng.shuffle(dest)
            for i,j in zip(range(a+rid,a+S,H),dest):
                w=('w',i)
                tree(i,w,keys[j]+3*u//5)
                add(w,i-1,10*n*u)
    tt=list(range(0,n-1,K))
    gaps=tt.copy()
    rng.shuffle(gaps)
    yparent=set()
    for a,(t,gap) in enumerate(zip(tt,gaps)):
        p=s+1+a
        path=[p]
        for r in range(1,k+1):
            w=('p',a,r)
            tree(path[-1],w,keys[gap]+8*u//25+2*u*r//(25*k))
            if r>=2:
                add(w,path[-2],u)
            path.append(w)
        path=[t]
        for r in range(1,2*k+1):
            w=('x',t,r)
            tree(path[-1],w,keys[t]+r*u//(32*(2*k+1)))
            if r>=3:
                add(w,path[-2],u)
            path.append(w)
        add(path[1],p,40*n*u)
        for j in range(1,J+1):
            i=t-L(j,D,ell,K)
            assert i not in yparent and i>s
            yparent.add(i)
            w=('y',t,j)
            tree(i,w,keys[i]+9*u//50)
            add(w,i-1,10*n*u)
            add(w,path[J-j+1],keys[t]+u+(1<<((j-1)*D))*u//16-keys[w])
    assert len(set(keys.values()))==len(keys)
    return s,adj,par,tt,J,D,K

def dijkstra(adj,s,limit=INF):
    d={s:0}
    cnt={s:1}
    i=0
    Q=[(0,i,s)]
    while Q:
        dist,_,a=heappop(Q)
        if dist!=d[a]:continue
        for b,w in adj[a].items():
            cand=dist+w
            if cand>limit:continue
            if cand<d.get(b,INF):
                d[b]=cand
                cnt[b]=cnt[a]
                i+=1
                heappush(Q,(cand,i,b))
            elif cand==d.get(b):
                cnt[b]+=cnt[a]
    return d,cnt

def check_graph(s,adj,par,check_edges):
    rev=defaultdict(set)
    for a,row in adj.items():
        for b in row:rev[b].add(a)
    for a in adj:
        assert len(adj[a])<=6 and len(rev[a])<=6
        assert any(rev[a]&adj[b].keys() for b in adj[a]), ('no directed triangle',a)
        if check_edges:
            dist,cnt=dijkstra(adj,a,max(adj[a].values()))
            for b,w in adj[a].items():
                assert dist[b]==w and cnt[b]==1, ('dominated arc or tie',a,b)
    reached={s}
    Q=[s]
    while Q:
        for b in rev[Q.pop()]:
            if b not in reached:
                Q.append(b)
                reached.add(b)
    assert len(reached)==len(adj)
    d,cnt=dijkstra(adj,s)
    assert len(d)==len(adj) and len(set(d.values()))==len(d)
    assert all(cnt[v]==1 and d[v]==d[p]+adj[p][v] for v,p in par.items())
    return rev,d

def local(adj,d,a,R):
    # Enumerate which first heads can price each vertex. For each head and length
    # keeping the lowest cost suffices under upper bounds at intermediate heads.
    pi={}
    for v in adj:
        if d[v] >= d[a]:continue
        for w,c in adj[v].items():
            if d[w]>=d[a]:pi[w]=min(pi.get(w,INF),d[v]+c)
    cur={(b,b):c for b,c in pi.items()}
    labels=cur.copy()
    for _ in range(1,R):
        nxt={}
        for (root,v),c in cur.items():
            for w,e in adj[v].items():
                if d[w]<d[a] or c+e>pi.get(w,INF):continue
                if c+e<labels.get((root,w),INF):
                    nxt[root,w]=min(nxt.get((root,w),INF),c+e)
        if not nxt: break
        labels.update(nxt)
        cur=nxt
    sources=defaultdict(set)
    for root,v in labels:sources[v].add(root)
    reach=set(pi)
    cur=pi.copy()
    mu=pi.copy()
    for _ in range(1,R):
        nxt={}
        for v,c in cur.items():
            for w,e in adj[v].items():
                if d[w]>=d[a] and c+e<mu.get(w,INF):
                    nxt[w]=min(nxt.get(w,INF),c+e)
        mu.update(nxt)
        reach.update(nxt)
        cur=nxt
    return pi,mu,reach,sources,labels

def test():
    graph_count=edges=checks=destinations=0
    phases=set()
    for ell,k,jitter in product((5,6,7,8),(2,3,4,5,6,7,8,10,12,15,16),(False,True)):
        if k>2**(ell-1):continue
        H=2 if ell<7 else 4
        s,adj,par,tt,J,D,K=instance(ell,k,H,jitter)
        edge_test = ell<=7
        rev,d=check_graph(s,adj,par,edge_test)
        if edge_test: edges+=sum(map(len,adj.values()))
        graph_count+=1
        for R in sorted({k,k+3,2*k}):
            for a in range(1,2**ell):
                arrivals=[]
                for t in tt:
                    delta=t-a
                    if delta<=R+4 or t+5>=2**ell:continue
                    offsets=[L(j,D,ell,K) for j in range(1,J+1)]
                    if min(abs(delta-x) for x in offsets)<=R+4:continue
                    j=next(j for j,e in enumerate(offsets,1) if e>delta)
                    if t+2+(1<<((j-1)*D))/16 >= 2**ell-1:continue
                    arrivals.append((t,j))
                if not arrivals:continue
                pi,mu,reach,sources,lab=local(adj,d,a,R)
                for t,j in arrivals:
                    x=('x',t,J-j+1)
                    assert x in pi and pi[x]==mu[x]
                    q=[x]
                    seen={x}
                    while q:
                        z=q.pop()
                        for y in (adj[z].keys()|rev[z]) & reach:
                            if y not in seen:seen.add(y);q.append(y)
                    assert all(isinstance(z,tuple) and z[:2]==('x',t) for z in seen)
                    r=J-j+1
                    for idx in range(r,r+k):
                        z=('x',t,idx)
                        assert z in seen and lab[x,z]==mu[z] and mu[z]<d[2**ell-1]
                    for z in seen:
                        if z[2]>r:
                            assert sources[z]=={x},(ell,k,R,a,t,j,z,sources[z])
                            destinations+=1
                    phases.add((J,j))
                    checks+=1
    print('graphs',graph_count,'unique direct geodesics checked',edges)
    print('cut, radius, anchor checks',checks,'downstream endpoints',destinations)
    print('port counts and active indices',sorted(phases))

if __name__=='__main__':test()
