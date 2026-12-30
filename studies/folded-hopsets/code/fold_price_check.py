"""Integer rectangles in sixteenths and signed networks with a hop bound."""
from itertools import product
from collections import Counter
from random import Random

def bins(left,right,D,stats):
    # Every cost in left and right is in units of 1/16. D uses whole units.
    assert all(p+q>=16*D[a,z] for a,p in left.items() for z,q in right.items())
    served={(a,z) for a,p in left.items() for z,q in right.items()
            if p+q<=16*D[a,z]+4}
    found=set()
    spent=0
    blocks={}
    for a,p in left.items():
        blocks.setdefault(p//4,[]).append(a)
    for T in set(D[a,z] for a,z in served):
        count=Counter()
        for j,U in blocks.items():
            V=[z for z,q in right.items() if 16*T-4*(j+1)<q<=16*T+4*(1-j)]
            count.update(V)
            for a in U:
                for z in V:
                    assert left[a]+right[z]<16*T+8 and D[a,z]<=T
                    if D[a,z]==T:found.add((a,z))
            spent+=len(U)+len(V)
        assert all(c<=2 for c in count.values())
    assert served<=found
    assert spent<=2*(len(left)+len(right))*(max(D.values())+1)
    stats['rectangular_inputs']+=1
    stats['quarter_ties']+=sum(left[a]+right[z]==16*D[a,z]+4 for a,z in served)
    stats['negative_left']+=min(left.values(),default=0)<0
    stats['negative_right']+=min(right.values(),default=0)<0
    return served

def exhaustive(stats):
    idx=list(product(range(2),range(3)))
    for costs in product(range(3),repeat=6):
        D=dict(zip(idx,costs))
        for t in range(-26,27):
            p={0:t,1:7-t}
            q={z:max(16*D[a,z]-p[a] for a in p) for z in range(3)}
            for slack in [(0,0,0),(4,3,1),(5,4,8)]:
                bins(p,{z:q[z]+slack[z] for z in q},D,stats)
        stats['tables']+=1

def prices(start,edges,k):
    rows=[{(s,s):0 for s in start}]
    for _ in range(k):
        cur={}
        for u,v,c in edges:
            for s in start:
                if (s,u) in rows[-1]:
                    cost=rows[-1][s,u]+c
                    if (s,v) not in cur or cur[s,v]>cost:cur[s,v]=cost
        rows.append(cur)
    return rows

def signed_network(rng,k,stats):
    A=range(3)
    Z=range(3,6)
    W=range(6,10)
    n=10
    # Every route leaves the origin set exactly once. The offset there
    # puts the total within 1/4 of an integer despite negative cycles.
    shift=[rng.randrange(5) for a in A]
    E=[(a,z,16*(150+rng.randrange(20))+shift[a]) for a in A for z in Z]
    for a in A:
        for w in W:
            if rng.randrange(4):E.append((a,w,16*(100+rng.randrange(12))+shift[a]))
    for w in W:
        for v in list(W)+list(Z):
            if rng.randrange(3):E.append((w,v,16*rng.randrange(-8,9)))
    E.append((6,6,-16))
    E.append((0,6,16*100+shift[0]))
    E.append((6,3,0))
    # Independent enumeration of all costs up to k, without zero padding.
    adj=[[] for _ in range(n)]
    for u,v,c in E:adj[u].append((v,c))
    best={}
    via={}
    def walk(a,u,depth,c,hit):
        if u in Z:
            if (a,u) not in best or best[a,u]>c:
                best[a,u]=c
                via[a,u]=hit
            elif best[a,u]==c:via[a,u]|=hit
            return
        if depth<k:
            for v,w in adj[u]:walk(a,v,depth+1,c+w,hit|{v})
    for a in A:walk(a,a,0,0,{a})
    D={pair:x//16 for pair,x in best.items()}
    assert min(D.values())>=0
    padded=E+[(w,w,0) for w in range(n)]
    assert len(padded)<=4*len(E)
    for deleted in [set(),{rng.choice(list(W))}]:
        sub=[(u,v,c) for u,v,c in padded if u not in deleted and v not in deleted]
        L=prices(A,sub,k)
        R=prices(Z,[(v,u,c) for u,v,c in sub],k)
        good={(a,z) for a,z in best if L[k][a,z]<=16*D[a,z]+4}
        if not deleted:
            assert all(L[k][a,z]==x for (a,z),x in best.items())
            seen=[set() for w in range(n)]
        else:
            assert set(best)-good<=seen[next(iter(deleted))]
        for j in range(k+1):
            at_j=set()
            for w in range(n):
                left={a:L[j][a,w] for a in A if (a,w) in L[j]}
                right={z:R[k-j][z,w] for z in Z if (z,w) in R[k-j]}
                S=bins(left,right,D,stats)
                at_j|=S
                if not deleted:seen[w]|=S
            assert at_j==good
        if not deleted:
            for w in range(n):
                assert seen[w]=={p for p,vs in via.items() if w in vs}
        else:
            stats['lost_pairs']+=len(best)-len(good)
    stats['networks']+=1

if __name__=='__main__':
    counter=Counter()
    exhaustive(counter)
    rng=Random(5231)
    for k in range(2,8):
        for _ in range(48):signed_network(rng,k,counter)
    print('sixteenths',sorted(counter.items()))
