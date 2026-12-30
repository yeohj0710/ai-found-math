"""Check the proposed upper hierarchy against the definitions on finite orders."""
from collections import defaultdict,Counter
from itertools import product
from probe_check import instance,check_graph,local
def run(ell,k,levels,R):
    H=2 if ell<7 else 4
    n=2**ell
    s,graph,par,anchors,J,D,K=instance(ell,k,H,True)
    rev,d=check_graph(s,graph,par,False)
    step=(ell+levels-1)//levels
    stats=Counter()
    def verify(U,a,b):
        assert min(d[v] for v in U)==d[a]
        if b-a==1:
            assert sum(1 for v in U if type(v)==tuple and v[0]=='w')<=1
            return
        stats['ordinary']+=1
        cap=max(d[v] for v in U)
        pi,mu,reach,sources,price=local(graph,d,a,R)
        # For the activation condition, retain only walks whose every prefix is optimal.
        active=set()
        for x in pi:
            if x not in U or pi[x]!=mu[x] or pi[x]>cap:continue
            area={x}
            frontier={x}
            for _ in range(1,R):
                new=set()
                for z in frontier:
                    for v,cost in graph[z].items():
                        if v in reach and mu[z]+cost==mu[v]<=cap and v not in area:
                            new.add(v)
                if not new:break
                frontier=new
                area.update(new)
            if len(area&U)>=k:
                stats['active']+=1
                active.add(x)
        for x in active:
            if type(x)==tuple and x[0]=='x':
                t,i=x[1:]
                assert x==min((y for y in pi if type(y)==tuple and y[:2]==('x',t)),key=pi.get)
                assert all((x,('x',t,j)) in price for j in range(i,i+k))
                stats['port']+=1
            else:
                assert x==a or (type(x)==tuple and x[0]=='p' and x[2]==1)
                # k true prices present among true descendants within the node.
                stack={x}
                seen={x}
                while stack:
                    z=stack.pop()
                    for v in graph[z]:
                        if par.get(v)==z and v in U and v not in seen:
                            stack.add(v)
                            seen.add(v)
                assert len(seen)>=k
                assert sum(price.get((x,v))==d[v] for v in seen)>=k
        stopped={v for v in U if type(v)==tuple and v[0]=='w' and par[v] not in U}
        for v in stopped:
            assert all(par.get(w)!=v for w in graph[v])
        width=max((b-a)>>step,1)
        blocks=defaultdict(set)
        for v in U-stopped:
            i=a
            while i+width<b and d[v]>=d[i+width]:i+=width
            blocks[i].add(v)
        assert sum(len(u) for u in blocks.values())+len(stopped)==len(U)
        for i,u in sorted(blocks.items()):
            assert d[i]==min(d[v] for v in u)
            assert max(d[v] for v in u)<d[i+width]
            verify(u,i,i+width)
    verify({v for v in graph if d[0]<=d[v]<d[n]},0,n)
    return stats
if __name__=='__main__':
    out=Counter()
    for ell,k in product((5,6,7),(2,3,5,8,12)):
        for levels in sorted({1,2,min(ell,k)}):
            for R in {k,2*k}:
                out.update(run(ell,k,levels,R))
                out['graphs']+=1
    print('hierarchies',out['graphs'],'ordinary main nodes',out['ordinary'],'active heads',out['active'],'path region heads',out['port'])
