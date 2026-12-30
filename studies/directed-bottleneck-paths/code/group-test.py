"""Reference checks for frozen layouts, pairs, loose incidences and group merger."""
from collections import defaultdict, Counter
from random import Random
import sys

C=Counter()
def trial(rng,n,g,random_edges=True):
    edges=set()
    adj=[set() for _ in range(n)]
    def add(i,j):
        if i==j or j in adj[i] or max(len(adj[i]),len(adj[j]))>=3:return
        adj[i].add(j)
        adj[j].add(i)
        if rng.randrange(2):i,j=j,i
        edges.add((i,j))
        if rng.randrange(2):edges.add((j,i))
    if random_edges:
        for i in range(1,n):add(i-1,i)
        order=list(range(n))
        rng.shuffle(order)
        for i,j in zip(order[::2],order[1::2]):add(i,j)
    else:
        for i in range(0,n-2,3):
            add(i,i+1)
            add(i+1,i+2)
            add(i+2,i)
            if i:add(i-1,i)
        for i in range(0,4*n):add(rng.randrange(n),rng.randrange(n))
    weights=list(edges)
    rng.shuffle(weights)
    price={e:i+1 for i,e in enumerate(weights)}
    # Ordinary registers here stand in for the ordered keys.
    ports=[[] for _ in range(n)]
    for u,v in sorted(edges):ports[u].append(v)
    offered={u:rng.randint(1,len(edges)+1) for u in range(n) if rng.randrange(3)==0}
    def freeze():
        linked=defaultdict(list)
        for (x,y) in edges:
            a,b=parent[x],parent[y]
            if len(member[a])>1 and len(member[b])>1:
                linked[(a,b)].append((pos[x],ports[x].index(y),pos[y]))
        return linked
    order=list(range(n))
    rng.shuffle(order)
    member={}
    while order:
        lim=min(len(order),rng.randint(2,g) if rng.randrange(3) else 1)
        member[len(member)]=order[:lim]
        order=order[lim:]
    parent={x:a for a in member for x in member[a]}
    pos={x:i for a in member for i,x in enumerate(member[a])}
    links=freeze()
    # Randomly remove a row from a stable list, join another list or start a new one.
    for _ in range(n//5):
        x=rng.randrange(n)
        before=parent[x]
        donor=member[before]
        if len(donor)<3:continue
        a=rng.choice(list(member))
        if a==before or len(member[a])>=g:continue
        if len(member[a])==1:
            # This atom changes type. Its old singleton is installed as well.
            changed={x,member[a][0]}
        else:changed={x}
        # Compacting a local array can move the last position.
        changed.add(donor[-1])
        affected={(u,v) for p in changed for y in adj[p] for u,v in [(p,y),(y,p)] if (u,v) in price}
        for u,v in affected:
            b,c=parent[u],parent[v]
            if min(len(member[b]),len(member[c]))>1:
                record=(pos[u],ports[u].index(v),pos[v])
                links[b,c].remove(record)
                if not links[b,c]:del links[b,c]
        j=pos[x]
        donor[j]=donor[-1]
        pos[donor[j]]=j
        donor.pop()
        pos[x]=len(member[a])
        member[a].append(x)
        parent[x]=a
        for u,v in affected:
            b,c=parent[u],parent[v]
            if min(len(member[b]),len(member[c]))>1:
                links[b,c].append((pos[u],ports[u].index(v),pos[v]))
        assert {k:sorted(x) for k,x in links.items()}=={k:sorted(x) for k,x in freeze().items()}
        C['rebinds']+=1
    high=rng.randrange(1,len(edges)+3)
    flat={a:sorted([(price[x,y],i,j) for i,x in enumerate(rows) for j,y in enumerate(ports[x])]
                   +[(offered[x],i,3) for i,x in enumerate(rows) if x in offered]) for a,rows in member.items()}
    class Group:
        def __init__(self,a):
            self.base={}
            self.old=[]
            self.seq=[]
            self.full=[]
            self.wait=defaultdict(list)
            self.low=set()
            self.inside={}
            self.insert(a)
        def insert(self,a):
            p=len(self.full)
            self.base[a]=p
            self.seq.append(a)
            self.full.extend(member[a])
            for w,i,j in flat[a]:
                if w>=high:break
                self.low.add((p+i,j))
            def put(i,j,h):
                assert (i,j) not in self.inside
                self.inside[i,j]=h
            if len(member[a])>1:
                for b in self.old+[a]:
                    for i,j,h in links.get((a,b),[]):put(p+i,j,self.base[b]+h)
                    if a==b:continue
                    for i,j,h in links.get((b,a),[]):put(self.base[b]+i,j,p+h)
                    C['old-pairs']+=1
                for switch,u,j,v in self.wait.pop(a,[]):
                    if switch:put(p+u,j,v)
                    else:put(u,j,p+v)
                    C['pending']+=1
                self.old.append(a)
            else:
                x=member[a][0]
                for y in adj[x]:
                    b=parent[y]
                    for u,v in [(x,y),(y,x)]:
                        if (u,v) not in price:continue
                        j=ports[u].index(v)
                        if b in self.base:
                            put(self.base[parent[u]]+pos[u],j,self.base[parent[v]]+pos[v])
                        elif len(member[b])>1:
                            ix=pos[y]
                            self.wait[b].append((y==u,p if x==u else ix,j,p if x==v else ix))
        def verify(self):
            got={(self.full[i],j):self.full[t] for (i,j),t in self.inside.items()}
            chosen=set(self.full)
            expect={(u,j):v for u in self.full for j,v in enumerate(ports[u]) if v in chosen}
            assert expect==got,(expect,got)
            current={i for i,j in self.low if j==3}
            outside=set()
            while True:
                prev=current.copy()
                for i,j in self.low:
                    if i in current and j!=3:
                        if (i,j) in self.inside:current.add(self.inside[i,j])
                        else:outside.add((self.full[i],ports[self.full[i]][j]))
                if current==prev:break
            visit=[u for u in chosen if offered.get(u,high)<high]
            answers=set()
            for x in visit:
                for y in ports[x]:
                    if price[x,y]>=high:continue
                    if y in chosen:
                        if y not in visit:visit.append(y)
                    else:answers.add((x,y))
            assert {self.full[i] for i in current}==set(visit) and answers==outside
            C['groups']+=1
            if any((v,u) in edges for (u,_),v in got.items()):C['with-opposites']+=1
    groups=[Group(a) for a in member]
    for grp in groups:grp.verify()
    while len(groups)>1:
        a=groups.pop(rng.randrange(len(groups)))
        b=groups.pop(rng.randrange(len(groups)))
        if len(a.seq)<len(b.seq):a,b=b,a
        rng.shuffle(b.seq)
        for u in b.seq:
            a.insert(u)
            a.verify()
        groups.append(a)
    C['graphs']+=1
if __name__=='__main__':
    r=Random(int(sys.argv[1]))
    for j in range(int(sys.argv[2])):trial(r,r.randint(5,47),r.randint(2,8),bool(j%2))
    print(dict(C))
