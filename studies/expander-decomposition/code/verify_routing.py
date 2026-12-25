"""Finite, direct checks for the main paper. Only Python's standard library is used.

Small fanouts force recursion. The reference code rebuilds all shortest paths,
recomputes support and expands walks. It does not implement the fast data
structures. The tests with scaled-down constants are identified in the output.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from heapq import heappush, heappop
from math import ceil, log2, isclose
from random import Random
import json

stats = Counter()
rng = Random(704922)
INF = 10**30


class Graph:
    def __init__(self, n, edges=()):
        self.n = n
        self.pair, self.cost = [], []
        self.adj = [[] for _ in range(n)]
        for edge in edges:
            self.add(*edge)

    def add(self, x, y, w=1):
        assert x != y and w >= 1
        i = len(self.pair)
        self.pair.append((x, y))
        self.cost.append(w)
        self.adj[x].append((y, i))
        self.adj[y].append((x, i))

    def search(self, sources, banned=(), remaining=None):
        d, prev = {}, {}
        heap = []
        for x in sources:
            if x not in d:
                d[x] = 0
                heappush(heap, (0, x))
        while heap:
            t, x = heappop(heap)
            if d[x] < t:
                continue
            for y, e in self.adj[x]:
                if e in banned or (remaining is not None and y not in remaining):
                    continue
                z = t + self.cost[e]
                if z < d.get(y, INF):
                    prev[y] = (x, e)
                    d[y] = z
                    heappush(heap, (z, y))
        return d, prev

    def trace(self, start, end, walk, simple=False):
        x, length, seen = start, 0, {start}
        for e in walk:
            i, j = self.pair[e]
            assert x in (i, j)
            x = i + j - x
            length += self.cost[e]
            if simple:
                assert x not in seen
            seen.add(x)
        assert x == end
        return length

    def erase(self, start, walk):
        nodes, pos, path = [start], {start: 0}, []
        for e in walk:
            i, j = self.pair[e]
            assert nodes[-1] in (i, j)
            y = i + j - nodes[-1]
            if y in pos:
                while nodes[-1] != y:
                    del pos[nodes.pop()]
                    path.pop()
                stats['loops_erased'] += 1
            else:
                path.append(e)
                pos[y] = len(nodes)
                nodes.append(y)
        return path

    def cut(self, S, V=None):
        return sum((x in S) != (y in S) for x, y in self.pair
                   if V is None or (x in V and y in V))

    def dist(self, s, t, banned=()):
        return self.search([s], banned)[0].get(t, INF)


def peel(G, loc, reqs, D, C):
    load, Z, record = Counter(), set(), []
    X = 0
    for left, right in reqs:
        assert len(left) == len(right)
        X += len(left)
        A, B = set(left), set(right)
        paths = []
        for y in sorted(right):
            d, prev = G.search([loc[x] for x in A], Z)
            u = loc[y]
            if d.get(u, INF) > D:
                continue
            rev = []
            while u in prev:
                u, e = prev[u]
                rev.append(e)
            x = min(z for z in A if loc[z] == u)
            W = rev[::-1]
            assert G.trace(loc[x], loc[y], W, True) <= D
            paths.append((x, y, W))
            for e in W:
                load[e] += 1
                if load[e] == C:
                    Z.add(e)
            A.remove(x)
            B.remove(y)
        record.append((paths, sorted(A), sorted(B)))
    assert C * len(Z) <= D * X and max(load.values(), default=0) <= C
    for _, A, B in record:
        dist = G.search([loc[x] for x in A], Z)[0]
        assert all(dist.get(loc[y], INF) > D for y in B)
    stats['peeling_calls'] += 1
    stats['saturations'] += len(Z)
    return record, Z


def separate(G, far, banned, d, tau, a):
    T = {x for pair in far for x in pair}
    assert len(T) == 2*len(far) and all(w == 1 for w in G.cost)
    assert all(G.dist(x, y, banned) > (6*tau+4)*d for x, y in far)
    original = {x: G.search([x], banned)[0] for x in T}
    active, rem = set(T), set(range(G.n))
    clusters = []
    while active:
        u = min(active)
        dist = G.search([u], banned, rem)[0]
        def things(r):
            P = {v for v, t in dist.items() if t <= r}
            return P, len(P & active)*sum(1+len(G.adj[v]) for v in P)
        for j in range(tau):
            I, lo = things(3*j*d)
            O, hi = things(3*(j+1)*d)
            if hi <= a*lo:
                break
        else:
            raise AssertionError('insufficient growth budget')
        kept, deactivated = I & active, O & active
        assert len(deactivated) <= len(T)//2 and a*len(kept) >= len(deactivated)
        clusters.append((kept, deactivated))
        active -= O
        rem -= things((3*j+1)*d)[0]
        for x in active:
            assert all(v in rem for v, r in original[x].items() if r <= d)
    clusters.sort(key=lambda p: -len(p[1]))
    L, R, size = [], [], 0
    for kept, deactivated in clusters:
        if 3*size < len(T):
            L.extend(sorted(kept))
            size += len(deactivated)
        else:
            R.extend(sorted(kept))
    q = min(len(L),len(R))
    assert 3*a*q >= len(T)
    assert all(original[x].get(y, INF) > d for x in L for y in R)
    stats['separations'] += 1
    stats['terminal_groups'] += len(clusters)
    return L[:q], R[:q]


@dataclass
class Failure:
    left: list
    right: list
    banned: set


class Node:
    def __init__(self, keys, height):
        self.keys, self.j = tuple(keys), height
        self.kids, self.links = {}, {}
        self.ch = {}
        self.support = set(keys)

    def expand(self, H, lookup):
        def substitute(x, walk):
            output = []
            for e in walk:
                l, r = H.pair[e]
                assert x in (l, r)
                output.extend(lookup[e] if x == l else lookup[e][::-1])
                x = l+r-x
            return output
        for i, child in self.kids.items():
            child.expand(H, lookup)
        for key, bundle in self.links.items():
            self.links[key] = [(x,y,substitute(x,w)) for x,y,w in bundle]

    def update(self, bad, B, denom):
        if len(self.keys)==1:
            return 0
        broken = sum(c.update(bad,B,denom) for c in self.kids.values())
        live, die = {}, False
        support = set().union(*(c.support for c in self.kids.values()))
        if (len(self.keys)-len(support))*denom > 2*self.j*len(self.keys):
            die = True
        for (i,j), bundle in self.links.items():
            hits = sum(bool(set(w)&bad) for _,_,w in bundle)
            broken += hits
            if 4*hits >= len(bundle):
                die = True
            live[i,j] = [(x,y,w) for x,y,w in bundle if x in support and y in support
                         and not (set(w)&bad)]
        if die:
            support.clear()
        else:
            for i,j in self.links:
                if self.kids[i].support and self.kids[j].support:
                    assert live[i,j]
        assert support <= self.support
        self.support, self.live = support, live
        assert ((len(self.keys)-len(support))*denom <=
                2*self.j*len(self.keys) + 16*B*denom**(self.j+1)*broken)
        return broken

    def query(self,x,y):
        assert x in self.support and y in self.support
        if x == y:
            return []
        i,j = self.ch[x], self.ch[y]
        if i == j:
            return self.kids[i].query(x,y)
        if i > j:
            return self.query(y,x)[::-1]
        u,v,w = self.live[i,j][0]
        return self.kids[i].query(x,u)+w+self.kids[j].query(v,y)

    def check(self,G,loc,E):
        for c in self.kids.values():
            c.check(G,loc,E)
        for (i,j),paths in self.links.items():
            assert 2*len(paths) >= min(len(self.kids[i].keys),len(self.kids[j].keys))
            assert len(set(x for x,_,_ in paths))==len(paths)
            assert len(set(y for _,y,_ in paths))==len(paths)
            for x,y,w in paths:
                assert G.trace(loc[x],loc[y],w)<=E
                stats['expanded_records']+=1


def construct(G, loc, j, B, D, L, d, tau, a, denom, physical=True):
    # Verify the whole control flow with small fanout and large capacity.
    keys=sorted(loc)
    s=len(keys)
    assert s<=B**j
    node=Node(keys,j)
    if s==1:
        return node
    b=min(B,s)
    blocks=[keys[i::b] for i in range(b)]
    idx={x:i for i,x in enumerate(keys)}
    # Graph labels stay global within a test for easy comparison.
    H=[Graph(max(keys)+1) for _ in blocks]
    lookup=[[] for _ in blocks]
    peel_d=D if physical else L
    def failed(far,Z):
        if physical:
            assert (D+1)*len(Z)<=len(far)
            assert all(G.dist(loc[x],loc[y],Z)>D for x,y in far)
            A,C=zip(*far)
            stats['physical_failures']+=1
            return Failure(list(A),list(C),Z)
        u,v=separate(G,far,Z,d,tau,a)
        assert 16*len(Z)<=len(u)
        return Failure(u,v,Z)
    while True:
        requests=[]
        for i,block in enumerate(blocks):
            if i in node.kids:
                continue
            out=construct(H[i],{x:x for x in block},j-1,B,D,L,d,tau,a,denom,False)
            if isinstance(out,Failure):
                requests.append((i,out))
            else:
                node.kids[i]=out
        if 2*denom*sum(len(blocks[i]) for i,_ in requests)<=s:
            break
        records,Z=peel(G,loc,[(r.left,r.right) for _,r in requests],peel_d,a**4)
        X=sum(len(x.left) for _,x in requests)
        if 2*sum(len(row[0]) for row in records)<X:
            return failed([(x,y) for _,A,C in records for x,y in zip(A,C)],Z)
        inserted=0
        for (i,r),(paths,_,_) in zip(requests,records):
            for x,y,w in paths:
                if any(set(H[i].pair[e])=={x,y} for e in r.banned):
                    continue
                assert H[i].dist(x,y,r.banned)>d-1
                assert H[i].dist(x,y)!=1
                H[i].add(x,y)
                lookup[i].append(w)
                inserted+=1
        assert inserted*4>=X
        stats['auxiliary_edges']+=inserted
    for i,c in node.kids.items():
        c.expand(H[i],lookup[i])
    joins=list(combinations(sorted(node.kids),2))
    req=[]
    for i,k in joins:
        x=min(len(blocks[i]),len(blocks[k]))
        req.append((blocks[i][:x],blocks[k][:x]))
    records,Z=peel(G,loc,req,peel_d,B*B*a**4)
    omit,far=set(),[]
    for (i,k),(paths,A,C) in zip(joins,records):
        if len(paths)<len(A):
            if not ({i,k}&omit):
                omit.update([i,k])
                far.extend(zip(A,C))
        else:
            node.links[i,k]=paths
    if 2*denom*sum(len(blocks[i]) for i in omit)>s:
        return failed(far,Z)
    for i in omit:
        del node.kids[i]
    node.links={ij:w for ij,w in node.links.items() if not (set(ij)&omit)}
    for i in node.kids:
        node.ch.update({x:i for x in blocks[i]})
    assert (s-len(node.ch))*denom<=s
    if physical:
        stats['constructed']+=1
        node.check(G,loc,D*L**(j-1))
    return node

def explicit_demands(M):
    side=ceil(M**0.5)
    E=[]
    for y in range(side):
        for x in range(side):
            source=(x+y*side)%M
            for u,v in ((x+2*y,y),(x+2*y+1,y),(x,y+2*x),(x,y+2*x+1)):
                target=((u%side)+side*(v%side))%M
                if source!=target:
                    E.append((source,target))
    used=[set() for _ in range(M)]
    rows=[]
    for x,y in E:
        i=0
        while i in used[x] or i in used[y]:
            i+=1
        if i==len(rows):
            rows.append([])
        rows[i].append((x,y))
        used[x].add(i)
        used[y].add(i)
    assert len(rows)<=63 and len(E)<=16*M
    assert max(map(len,used))<=32
    return rows


def entropy(m):
    W=sum(m)
    assert W>0
    return sum(x*log2(W/x) for x in m if x)


def grow(G,u,far,t,R):
    M=sum(u)
    D=4*(t+1)*R
    assert all(G.dist(x,y)>D for x,y in far)
    assert sum(G.cost)<=64*M and R>=16*(1+2**t)
    seeds=[{x} for x,w in enumerate(u) if w]
    for j in range(t+1):
        p=2**(t-j)
        k=len(seeds)
        assert 1<=k<=2**p
        U=set(range(G.n))
        groups=[]
        volume=0
        costs=0
        for S in seeds:
            X=S&U
            if not X:
                continue
            d=G.search(X,remaining=U)[0]
            # V is scaled by the current seed count k.
            V=M
            for i in range(R):
                Y={x for x,r in d.items() if r<=i}
                price=G.cut(Y,U)
                if k*R*price<=16*(1+p)*V:
                    break
                V+=k*price
            else:
                raise AssertionError('radius not found')
            assert all(G.dist(x,y)<=2*(j+1)*R for x,y in combinations(Y,2))
            volume+=V
            costs+=price
            groups.append(Y)
            U-=Y
        assert all(not s&U for s in seeds)
        assert volume<=65*k*M and costs*R<=2080*p*M
        masses=[sum(u[x] for x in Y) for Y in groups]
        keep=[Y for Y,w in zip(groups,masses) if j<t and w*(2**(p//2))>=M]
        lost=sum(masses)-sum(u[x] for Q in keep for x in Q)
        stats['growth_stages']+=1
        if 2*(t+1)*lost>=M:
            if U:
                groups.append(U)
                masses.append(sum(u[x] for x in U))
            assert sum(masses)==M and max(masses)<=M-len(far)
            assert 2*costs==sum(G.cut(Q) for Q in groups)
            assert costs*R<=2**36*(t+1)*entropy(masses)+1e-7
            stats['metric_partitions']+=1
            stats['metric_crossings']+=costs
            return groups
        seeds=keep
    raise AssertionError('no partition')


def price_test(G,loc,*,B=3,h=3,D=5,block=None):
    # A small block exercises the update branch. If it is used we check
    # the actual weighted cost and the resulting scaled bound directly.
    M=len(loc)
    assert len(G.pair)<=M and M<=B**h
    d,tau=2*h*h+1,4*h**3
    L=(6*tau+4)*d
    a=max(10**4,(D+1)*L)
    F=D*(2*L)**h
    step=block or F
    price=[1]*len(G.pair)
    bonus=[0]*len(G.pair)
    load=Counter()
    routed=[]
    missing=Counter()
    total=0
    for edges in explicit_demands(M):
        todo=list(edges)
        far=[]
        while todo:
            sub={x:loc[x] for e in todo for x in e}
            node=construct(G,sub,h,B,D,L,d,tau,a,1000*h)
            if isinstance(node,Failure):
                for e in node.banned:
                    bonus[e]+=D+1
                    G.cost[e]+=D+1
                far+=list(zip(node.left,node.right))
                hit=set(node.left+node.right)
                left=[]
                for x,y in todo:
                    if x in hit or y in hit:
                        missing[loc[x]]+=4
                        missing[loc[y]]+=4
                    else:
                        left.append((x,y))
                assert len({x for e in far for x in e})==2*len(far)
                assert all(G.dist(loc[x],loc[y])>D for x,y in far)
                if len(far)*2**22>=M:
                    assert sum(price)-len(price)<=total//step
                    if block is None:
                        assert sum(G.cost)<=64*M
                    stats['priced_failures']+=1
                    return
                todo=left
                continue
            bad=set()
            node.update(bad,B,1000*h)
            left=[]
            for x,y in todo:
                if x not in node.support or y not in node.support:
                    left.append((x,y))
                    continue
                walk=node.query(x,y)
                assert not (bad & set(walk))
                path=G.erase(loc[x],walk)
                length=G.trace(loc[x],loc[y],path,True)
                assert length<=F
                total+=length
                routed.append((x,y,path))
                for e in path:
                    load[e]+=1
                    if load[e]%step==0:
                        price[e]*=2
                        G.cost[e]=price[e]+bonus[e]
                        bad.add(e)
                        stats['price_doublings']+=1
                if not path:
                    stats['empty_routes']+=1
                if bad:
                    node.update(bad,B,1000*h)
                stats['priced_routes']+=1
            assert len(left)<len(todo)
            todo=left
    assert (sum(price)-len(price))*step<=total
    assert max(load.values(),default=0)<=step*(1+ceil(log2(2*F)))
    if block is None:
        assert sum(G.cost)<=64*M
        stats['standard_price_success']+=1
    else:
        stats['scaled_price_success']+=1
    assert sum(missing.values())<=M/1024
    counts=Counter(loc.values())
    K=4*max(load.values(),default=0)
    for mask in range(1<<G.n):
        S={i for i in range(G.n) if mask>>i&1}
        w=sum(counts[x] for x in S)
        assert min(w,M-w)<=K*G.cut(S)+sum(missing[x] for x in S)
        stats['priced_cut_checks']+=1


def hierarchy_checks():
    for B,h,n in [(2,4,13),(3,3,22),(4,2,14),(5,2,19),(4,3,34)]:
        G=Graph(n,[(i,(i+1)%n,1+(i%2)) for i in range(n)]+[(0,j,3) for j in range(2,n-1)])
        loc={i:(i+2)%n for i in range(n)}
        node=construct(G,loc,h,B,12,120,3,6,10**4,1000*h)
        assert isinstance(node,Node)
        f=0
        edges=list(range(len(G.pair)))
        rng.shuffle(edges)
        for _ in range(1+len(edges)):
            bad=set(edges[:f])
            node.update(bad,B,1000*h)
            for x,y in combinations(sorted(node.support),2):
                walk=node.query(x,y)
                assert not set(walk)&bad
                length=G.trace(loc[x],loc[y],walk)
                assert length<=12*(2*120)**h
                path=G.erase(loc[x],walk)
                assert G.trace(loc[x],loc[y],path,True)<=length
                stats['supported_pair_checks']+=1
            stats['failure_states']+=1
            f+=1
        assert not node.support

    # Two child expanders. This explicit table leaves several routes
    # after failures and checks partial and complete losses of a child.
    n=48
    G=Graph(n,[(i,j) for i,j in combinations(range(n),2)])
    e_id={e:i for i,e in enumerate(G.pair)}
    root=Node(range(n),2)
    for i in range(4):
        keys=list(range(12*i,12*(i+1)))
        child=Node(keys,1)
        root.kids[i]=child
        for x in keys:
            child.kids[x]=Node([x],0)
            child.ch[x]=x
            root.ch[x]=i
        for x,y in combinations(keys,2):
            child.links[x,y]=[(x,y,[e_id[x,y]])]
    for i,j in combinations(range(4),2):
        root.links[i,j]=[(x,y,[e_id[x,y]]) for x,y in zip(root.kids[i].keys,root.kids[j].keys)]
    bad=set()
    for step in range(4):
        root.update(bad,12,2000)
        assert bool(root.support)==(step<3)
        for x,y in combinations(sorted(root.support),2):
            path=root.query(x,y)
            assert not bad&set(path)
            assert G.trace(x,y,path)<=3
            stats['supported_pair_checks']+=1
        stats['failure_states']+=1
        bad.add(e_id[step,step+12])

def check_ladder():
    for idx in range(54):
        n=6+idx%8
        mid=n//2
        t=4
        R=(1+2**t)*16+(idx%6)*96
        D=4*(t+1)*R
        E=[]
        for start,end in [(0,mid),(mid,n)]:
            for x in range(start,end-1):
                E.append((x,x+1,1+rng.randrange(4)))
            for _ in range(12):
                x,y=rng.sample(range(start,end),2)
                E.append((x,y,rng.choice([1,2,3,7])))
        w=[rng.randint(8,35) for _ in range(n)]
        if idx%2==0:
            E.append((mid-1,mid,D+1))
            w=[x*4 for x in w]
        G=Graph(n,E)
        far=[(x,x+mid) for x in range(mid)]
        assert len(far)*2**22>=sum(w)
        Q=grow(G,w,far,t,R)
        assert set.union(*Q)==set(range(n)) and sum(map(len,Q))==n
        assert all(not ({x,y}<=S) for x,y in far for S in Q if sum(w[i] for i in S)>sum(w)/2)

    # Disconnected paths at actual integer radii. All lengths equal one.
    for t in (3,4,5):
        R=16*(1+2**t)
        n=12
        G=Graph(n,[(i,i+1) for i in range(n-1) if i!=5])
        grow(G,[1]*n,[(i,i+6) for i in range(6)],t,R)


def check_induction():
    # Independent small counts. No subdivision or decremental index.
    for n in range(2,11):
        for _ in range(12):
            E=[(i,i+1,1+rng.randrange(4)) for i in range(n-1)]
            E+=[(*rng.sample(range(n),2),1+rng.randrange(4)) for _ in range(n)]
            G=Graph(n,E)
            loc={x:rng.randrange(n) for x in range(2*n)}
            reqs=[]
            for k in range(4):
                v=rng.sample(range(2*n),2*n)
                reqs.append((v[:n],v[n:]))
            peel(G,loc,reqs,2+n%9,1+n%3)
    for n in [4,8,14,19,21]:
        a=n//2
        G=Graph(n,[(i,i+1) for i in range(n-1) if i!=a-1])
        separate(G,[(i,i+a) for i in range(a)],set(),1,10,max(n**2,16))
    for n in (91,133,151):
        G=Graph(n,[(i,i+1) for i in range(n-1)])
        separate(G,[(i,i+n-12) for i in range(12)],set(),1,3,n+1)


def transfer_checks():
    from fractions import Fraction as Q
    for n in range(2,10):
        for _ in range(8):
            E=[tuple(rng.sample(range(n),2)) for _ in range(n+1)]
            J=Graph(n,E)
            w=[len(J.adj[x])+rng.randint(1,8) for x in range(n)]
            W=sum(w)
            # A test substitute for (1) with distortion two.
            P=2
            A=[rng.choice([Q(1,2),1,2]) for _ in E]
            z=Q(1+rng.randrange(5),16)
            u=[int(x/z) for x in w]
            Y=[int(x/(P*z)) for x in A]
            rho=[a-z*b for a,b in zip(w,u)]
            M=sum(u)
            assert z*M*2>=W and sum(Y)*2<=M
            for mask in range(1<<n):
                X=[i for i in range(n) if mask>>i&1]
                s=sum(w[i] for i in X)
                t=sum(u[i] for i in X)
                c=J.cut(X)
                sub=sum(q for (x,y),q in zip(E,Y) if (x in X)!=(y in X))
                assert z*sub<=c<=P*P*z*(sub+len(Y))
                if s<=W/2:
                    assert s<=2*z*min(t,M-t)+sum(rho[i] for i in X)
                assert entropy([s,W-s])+1e-8>=float(z)*entropy([t,M-t])
                stats['transfer_cuts']+=1
            parts=[[i] for i in range(n)]
            while len(parts)>1:
                A0=parts.pop()
                B0=parts.pop()
                r=sum(w[i] for i in A0)
                s=sum(w[i] for i in B0)
                delta=entropy([r,s])
                assert isclose(delta,(s+r)*log2(s+r)-s*log2(s)-r*log2(r),abs_tol=1e-9)
                parts.insert(0,A0+B0)
                stats['entropy_merges']+=1


if __name__=='__main__':
    check_induction()
    check_ladder()
    hierarchy_checks()
    for n in (4,5,6,7,8,9,10):
        for mode in ('original','stress','disconnected'):
            E=[(i,i+1) for i in range(n-1)]
            if mode=='disconnected':
                E.pop(n//2)
            else:
                E.append((0,n-1))
            G=Graph(n,E)
            loc={x:x%n for x in range(n+n//2)}
            price_test(G,loc,D=7,block=3 if mode=='stress' else None)
    transfer_checks()
    for k in ['auxiliary_edges','supported_pair_checks','price_doublings','metric_crossings',
              'priced_failures','standard_price_success','transfer_cuts','saturations']:
        assert stats[k]>0,k
    print(json.dumps({
        "seed":704922, "checks":dict(sorted(stats.items())),
        "scope":"Small direct path and pricing simulations, finite metric and transfer checks. No asymptotic or novelty verification.",
        "limitations":["The fanout, some distances and saturation capacities use test parameters.",
                       "Search and support are recomputed by direct scans. Stress prices use a shorter block.",
                       "Cut comparisons use a synthetic two-sided approximation. Trimming is tested separately."],
    },indent=2))
