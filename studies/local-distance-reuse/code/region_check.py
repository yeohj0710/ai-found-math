"""Independent construction of the layered region, including trees, pruning and reverses."""
from collections import deque,defaultdict
from itertools import product
from heapq import heappush,heappop
def shortest(graph,starts):
    dist={};parent={};ways={}
    queue=[]
    for v,price in starts:
        dist[v]=price
        parent[v]=None
        ways[v]=1
        heappush(queue,(price,v))
    while queue:
        w,v=heappop(queue)
        if w!=dist[v]:continue
        for y,c in graph[v].items():
            z=w+c
            if z<dist.get(y,float('inf')):
                dist[y]=z
                ways[y]=ways[v]
                parent[y]=v
                heappush(queue,(z,y))
            elif z==dist.get(y):
                ways[y]+=ways[v]
    return dist,parent,ways
def check(p,d,B,copies):
    r=1<<(p*B-1).bit_length()
    ext=list(product(range(B),repeat=d))
    U=list(product(range(r),repeat=d))
    forward=[];back=[];tags={};lvl=[]
    def new(level):
        n=len(forward);forward.append({});back.append(set());lvl.append(level)
        return n
    def arc(x,y,w=1):
        assert lvl[y]==lvl[x]+1 and y not in forward[x]
        forward[x][y]=w
        back[y].add(x)
    def branch(x,r,direction=1):
        leaves=[x]
        while len(leaves)<r:
            fresh=[]
            for a in leaves:
                for _ in range(2):
                    b=new(lvl[a]+direction)
                    if direction==1:arc(a,b)
                    else:arc(b,a)
                    fresh.append(b)
            leaves=fresh
        return leaves
    def scaled(x):return tuple(p*u for u in x)
    root=new(0)
    ports=dict(zip(ext,branch(root,len(ext))))
    starts={a:branch(v,copies) for a,v in ports.items()}
    ends={}
    for copy in range(copies):
        layer={scaled(a):s[copy] for a,s in starts.items()}
        depth=lvl[next(iter(layer.values()))]
        for x in U:
            if x not in layer:layer[x]=new(depth)
        for it in range(p*d+1):
            if it%d==0:
                depth+=1
                for x,b in layer.items():
                    z=new(depth)
                    arc(b,z)
                    tags[b,z]=(copy,it//d,x)
                    layer[x]=z
            if it==p*d:break
            depth+=2*(r.bit_length()-1)+1
            nxt={x:new(depth) for x in U}
            entering={x:branch(v,r,-1) for x,v in nxt.items()}
            j=it%d
            for x,v in layer.items():
                for b,leaf in enumerate(branch(v,r)):
                    y=x[:j]+(b,)+x[j+1:]
                    arc(leaf,entering[y][x[j]],1+(b-x[j])**2)
            layer=nxt
        for z in ext:ends[copy,z]=layer[scaled(z)]
    def reach(seeds,graph):
        seen=set(seeds)
        queue=list(seen)
        while queue:
            for v in graph[queue.pop()]:
                if v not in seen:seen.add(v);queue.append(v)
        return seen
    alive=reach([root],forward)&reach(ends.values(),back)
    assert all(y in alive for y in ports.values())
    assert len(alive)<=4*len(ext)*copies+copies*(12*p*d*r**(d+1))
    leaves={}
    for key,x in ends.items():
        leaves[key]=branch(x,4)
        alive.update(reach([x],forward))
    adj={x:{y:c for y,c in forward[x].items() if y in alive} for x in alive}
    assert all(len(adj[x])<=2 and len(back[x]&alive)<=2 for x in alive)
    big=1000*(r*r+1)*(max(lvl)+1)
    pairs={(x,z) for x in alive for y in adj[x] for z in adj[y]}
    for x,z in pairs:
        assert lvl[x]+2==lvl[z]
        adj[z][x]=big
    assert reach([root],adj)==alive
    rev=defaultdict(set)
    for x in adj:
        for y in adj[x]:rev[y].add(x)
    assert reach([root],rev)==alive
    assert all(len(adj[x])<=6 and len(rev[x])<=6 and
               any(rev[x]&adj[y].keys() for y in adj[x]) for x in alive)
    paths=0
    for index,a in enumerate(ext):
        # Earlier entries are present and more expensive than the newly enabled one.
        offers=[(ports[b],(index-i)*big) for i,b in enumerate(ext[:index+1])]
        dist,pred,ways=shortest(adj,offers)
        for (c,z),targets in leaves.items():
            expect=[(c,i,tuple((p-i)*s+i*t for s,t in zip(a,z))) for i in range(p+1)]
            for u in targets:
                assert dist[u]<big and ways[u]==1
                v=u
                route=[]
                while pred[v]!=None:
                    if (pred[v],v) in tags:route.append(tags[pred[v],v])
                    v=pred[v]
                assert v==ports[a] and route[::-1]==expect
                paths+=1
    return len(alive),sum(map(len,adj.values())),paths
if __name__=='__main__':
    n=e=q=cases=0
    for p,d,B,copies in product((2,3,4),(1,2),(2,4),(1,2)):
        if d==2 and p*B>8:continue
        nn,ee,qq=check(p,d,B,copies)
        n+=nn;e+=ee;q+=qq;cases+=1
    print('layered examples',cases,'vertices',n,'arcs',e,'priced paths',q)
