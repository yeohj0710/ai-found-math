"""Test projective contraction and the two alternatives for a ball on finite examples."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random

def add(x,y,a=1,b=1):
    return tuple((a*u+b*v)%P for u,v in zip(x,y))
def scale(x,a):
    return tuple((a*u)%P for u in x)
def inv(a):
    return pow(a,-1,P)
def support(x):
    return {i for i,y in enumerate(x) if y}

def verify(xs,relations):
    # relation (i,j,a,b,y), including nonzero coefficients even at zero vectors
    # A color is a consecutive block of nine coordinates.
    labels={}
    seen=set()
    adj=defaultdict(list)
    for ei,(i,j,a,b,y) in enumerate(relations):
        assert a%P and b%P and add(xs[i],xs[j],a,b)==y
        u=support(y)
        assert len(u)==3 and min(u)//9==max(u)//9
        c=min(u)//9
        for p in combinations(sorted(u),2):
            assert p not in seen
            seen.add(p)
        labels[ei]=c
        adj[i].append(ei)
        adj[j].append(ei)
    stats['edges']+=len(relations)
    todo=set(adj)
    while todo:
        v=min(todo)
        vertices={v}
        tree=[]
        es=set()
        q=[v]
        for u in q:
            for i in adj[u]:
                es.add(i)
                a,b=relations[i][:2]
                w=a+b-u
                if w not in vertices:
                    vertices.add(w)
                    tree.append(i)
                    q.append(w)
        todo.difference_update(vertices)
        active=set(labels[i] for i in es)
        assert len(active)<=len(vertices)
        projected=0
        for c in sorted(active):
            def proj(x):
                return x[c*9:c*9+9]
            rep={}
            fac={}
            for u in vertices:
                z=proj(xs[u])
                f=next((a for a in z if a),1)
                rep[u]=scale(z,inv(f))
                fac[u]=f
            vv=set(rep.values())
            projected+=len(vv)
            assert len(vv)<=1+sum(labels[e]==c for e in tree)
            edges=[]
            for i in sorted(es):
                u,v,a,b,y=relations[i]
                if labels[i]!=c:
                    assert rep[u]==rep[v]
                    stats['contractions']+=1
                    continue
                u,v,a,b,y=rep[u],rep[v],a*fac[u]%P,b*fac[v]%P,proj(y)
                stats['loops']+=int(u==v)
                assert add(u,v,a,b)==y
                edges.append((u,v,a,b,y))
            n=len(edges)
            assert len(vv)<=n+1
            while edges:
                root=edges[0][0]
                data={root:(1,(0,)*9)}
                r=0
                while True:
                    touched=[e for e in edges if e[0] in data or e[1] in data]
                    inside=[e for e in touched if e[0] in data and e[1] in data]
                    if len(touched)<=2*len(inside):break
                    r+=1
                    assert r<=n.bit_length()+1
                    for u,v,a,b,y in touched:
                        if v in data: u,v,a,b=v,u,b,a
                        if v in data: continue
                        h,w=data[u]
                        data[v]=(-a*inv(b)*h%P,add(y,w,inv(b),-a*inv(b)))
                assert all(add(root,w,h,1)==u and len(support(w))<=3*r
                           for u,(h,w) in data.items())
                cancel=True
                for u,v,a,b,y in inside:
                    h=(a*data[u][0]+b*data[v][0])%P
                    if h:
                        cancel=False
                        assert len(support(root))<=6*r+3
                stats['cancel' if cancel else 'solve']+=1
                if not cancel and all(u!=v for u,v,_,_,_ in inside):
                    stats['nonloop_solve']+=1
                sets={u:support(data[u][1] if cancel else u) for u in data}
                assert all(len(s)<=9*r+3 for s in sets.values())
                used=set()
                for u,v,a,b,y in inside:
                    s=support(y)
                    assert s<=sets[u]|sets[v]
                    k=u if len(s&sets[u])>=2 else v
                    pair=tuple(sorted(s&sets[k])[:2])
                    assert len(pair)==2 and (k,pair) not in used
                    used.add((k,pair))
                edges=[e for e in edges if e[0] not in data and e[1] not in data]
        assert projected<=2*len(vertices)-1
        stats['components']+=1
    stats['instances']+=1

def triples(groups):
    for c,i,j in product(range(groups),range(3),range(3)):
        ids={9*c+i,9*c+3+j,9*c+6+(i+j)%3}
        yield tuple(int(r in ids) for r in range(9*groups))

def exhaustive():
    # Enumerate all unordered sets of four binary vectors of length six,
    # fixing the common translation by requiring zero among the vectors.
    # Each dictionary may supply any subset of the requested Pasch configuration.
    ys=[tuple(int(i in s) for i in range(6))+(0,)*3
        for s in [{0,1,2},{0,3,4},{1,3,5},{2,4,5}]]
    zs=[x+(0,)*3 for x in product(range(2),repeat=6)]
    rich=0
    for a,b,c in combinations(zs[1:],3):
        xs=[zs[0],a,b,c]
        found={}
        for i,j in combinations(range(4),2):
            y=add(xs[i],xs[j])
            if y in ys:found[y]=(i,j,1,1,y)
        rich+=len(found)==len(ys)
        verify(xs,list(found.values()))
    assert rich>0
    print('binary dictionaries',39711,'supporting all four queries',rich)

def random_trials(p,rng):
    for _ in range(320):
        g=rng.randint(1,5)
        ys=list(triples(g))
        rng.shuffle(ys)
        xs=[(0,)*(9*g),tuple(rng.randrange(p) for _ in range(9*g))]
        edges=[]
        for y in ys:
            a,b=rng.randrange(1,p),rng.randrange(1,p)
            i=rng.randrange(1,len(xs))
            if rng.randrange(6)==0:
                i=0
            if p>2 and rng.randrange(9)==0:
                i=j=len(xs)
                a=b=1
                xs.append(scale(y,inv(2)))
            else:
                j=len(xs)
                xs.append(add(y,xs[i],inv(b),-a*inv(b)))
            edges.append((i,j,a,b,y))
        verify(xs,edges)

def odd_cycles():
    # The three sums x+y, y+z, z+x are prescribed and fix all three vectors.
    for ys in combinations(triples(1),3):
        a,b,c=ys
        x=scale(add(add(a,c),b,1,-1),inv(2))
        y=add(a,x,1,-1)
        z=add(c,x,1,-1)
        assert add(y,z)==b
        verify([x,y,z],[(0,1,1,1,a),(1,2,1,1,b),(2,0,1,1,c)])

if __name__=='__main__':
    stats=Counter()
    P=2
    exhaustive()
    for P in (2,3,7,17):
        random_trials(P,Random(31415+P))
        if P!=2:odd_cycles()
    assert min(stats[x] for x in ('cancel','solve','loops','contractions','nonloop_solve'))>0
    print('verified',sorted(stats.items()))
    # Negative control. With two marks, r+r singleton cells serve r^2 answers.
    print('two-mark control, cells and answers',[(2*r,r*r) for r in (8,32,128)])
