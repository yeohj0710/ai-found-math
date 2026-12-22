"""Small instance tests for the polylogarithmic price bound. Run without -O, Python >=3.11."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
import json
from attractor_lower import polylog_encoding
if not __debug__:raise RuntimeError('Assertions required')

def graph_case(m,edges,stats):
    adj=[{v for v in range(m) if tuple(sorted((i,v))) in edges} for i in range(m)]
    delta=max(map(len,adj))
    col=[]
    for s in adj:
        used={col[i] for i in s if i<len(col)}
        col.append(min(set(range(m))-used))
    gap=b'0'*(2*m+1)
    def token(i):
        return b'11'+b'0'*(i+1)+b'11'
    words=[None]*m
    children=[{} for _ in range(m)]
    for i in sorted(range(m),key=col.__getitem__):
        s=token(2*i)+gap
        for j in sorted(adj[i]):
            if col[j]<col[i]:
                children[i][j]=len(s)
                s+=words[j]+gap
        words[i]=s+token(2*i+1)
    text=b''; top={}; actual=set()
    def visit(a,i):
        actual.add((a,i))
        for j,o in children[i].items():visit(a+o,j)
    order=[(i,0,0) for i in range(m)]
    order.extend((i,l,1-l) for i in range(m) for l in (1,0))
    for i,left,right in order:
        s=words[i]
        a=len(text)
        if not left and not right:
            top[i]=a
            visit(a,i)
        else:
            for j,o in children[i].items():visit(a+o-left,j)
        text+=s[left:len(s)-right]+gap
    text+=b'0'*17
    n=len(text);L=(n+1).bit_length()
    assert delta+1<=L
    found=set(); hits=[0]*n
    for i,s in enumerate(words):
        a=text.find(s)
        while a>=0:
            found.add((a,i))
            for j in range(a,a+len(s)):hits[j]|=1<<i
            a=text.find(s,a+1)
    assert found==actual
    assert max(x.bit_count() for x in hits)<=delta+1
    cheap=[i for i,x in enumerate(hits) if not x]
    marks={i for i in cheap if i==0 or i==n-1 or hits[i-1] or hits[i+1] or text[i]==49}
    assert len(marks)<=2*(m+2*len(edges)+1)+14*m
    assert max(map(len,text.split(b'1')))==len(gap)+17
    # Compare EVERY factor that could avoid the selected cheap marks.
    pref=[0]
    for i in range(n):pref.append(pref[-1]+(i in marks))
    cuts=[-1]+sorted(marks)+[n]
    missed=set()
    for k in range(1,max(b-a for a,b in zip(cuts,cuts[1:]))):
        stats['intervals']+=n-k+1
        uncovered={text[i:i+k] for i in range(n-k+1) if pref[i+k]==pref[i]}
        uncovered.difference_update(text[i:i+k] for i in range(n-k+1) if pref[i+k]!=pref[i])
        missed.update(uncovered)
    assert missed==set(words)
    full=(1<<m)-1
    codes={}
    for x in range(1,full+1):
        group=[i for i in range(m) if x>>i&1]
        if not set(combinations(group,2))<=edges:continue
        path=sorted(group,key=col.__getitem__,reverse=True)
        pos=top[path[0]]+sum(children[i][j] for i,j in zip(path,path[1:]))
        assert hits[pos]==x and pos not in codes.values()
        codes[x]=pos
    # Compare the public implementation with the independently constructed forest.
    system={x:frozenset(i for i in range(m) if x>>i&1) for x in codes}
    T,W,C,P,S=polylog_encoding(m,system.values(),padding=17)
    assert T==text and W==words and marks==S
    assert P=={pos:system[x] for x,pos in codes.items()}
    assert C==[1 if not x else L**2 if i in P else L**3 for i,x in enumerate(hits)]
    hist=Counter(hits)
    stats.update(graphs=1,cliques=len(codes),nodes=len(actual),cheap=len(cheap),selected=len(marks))
    return codes,hist,L,n,delta

def optimum(m,cost):
    dp=[10**30]*(1<<m);dp[0]=0
    for a in range(1<<m):
        for x,c in cost.items():dp[a|x]=min(dp[a|x],dp[a]+c)
    return dp[-1]

def check():
    stats=Counter()
    for m in range(1,5):
        pairs=list(combinations(range(m),2))
        full=(1<<m)-1
        mask={x:sum(1<<j for j,(a,b) in enumerate(pairs) if x>>a&1 and x>>b&1) for x in range(1,full+1)}
        @lru_cache(None)
        def case(bits):
            return graph_case(m,{p for j,p in enumerate(pairs) if bits>>j&1},stats)
        for sys in range(1<<full):
            family={x:1 for x in mask if sys>>(x-1)&1}
            u=e=0
            for x in family:u|=x;e|=mask[x]
            if u!=full:continue
            codes,hist,L,n,delta=case(e)
            assert family.keys()<=codes.keys()
            tau=optimum(m,family)
            # Removing a choice leaves the same text for a fixed adjacency graph.
            # Only its designated price changes. Retain the cheapest bit per signature.
            cost={x:(L**2 if x in family else L**3) for x in hist if x}
            assert all(c>=L**2*(1 if x in family else x.bit_count()) for x,c in cost.items())
            assert optimum(m,cost)==tau*L**2
            stats['price_checks']+=1
            stats['coverable_systems']+=1
            if any(x and x not in family and x.bit_count()>1 for x in hist):stats['extra_paths']+=1
        assert case.cache_info().currsize==1<<len(pairs)
    return stats


def extra():
    from check_att_lower import missed
    from attractor import solve
    from fractions import Fraction
    # Six full instances, including a path whose elements need not form a choice.
    for m,family in [(1,[(0,)]),(2,[(0,),(1,)]),(2,[(0,1)]),
                     (3,[(0,1),(1,2),(0,2)]),(3,[(0,1),(1,2)]),
                     (3,[(0,),(1,),(2,),(0,1,2)])]:
        T,W,C,P,S=polylog_encoding(m,family)
        L=(len(T)+1).bit_length()
        tau=optimum(m,{sum(1<<i for i in g):1 for g in family})
        sol=solve(T,C)
        picked=set(sol.positions)
        assert sol.cost>=tau*L**2 and sol.cost==sum(C[p] for p in picked)
        assert not missed(T,[i in picked for i in range(len(T))])
    # Verify the fractional assignment without materializing 2^(m^2) trailing zeros.
    # Extra zeros retain the first cheap endpoint. The last mark moves to the new end.
    for b in (1,2):
        elements=list(combinations(range(2*b),b))
        m=len(elements)
        family=[{i for i,x in enumerate(elements) if j in x} for j in range(2*b)]
        T,W,C,P,S=polylog_encoding(m,family)
        L=(len(T)+2**(m*m)+1).bit_length()
        assert L>=m*m and len(S)<=2*m*m+14*m+2
        assert missed(T,[i in S for i in range(len(T))])==set(W)
        assert sum(Fraction(1,b) for _ in P)==2
        for i,word in enumerate(W):
            hit={p for p in P if T.find(word,max(0,p-len(word)+1),p+len(word))!=-1}
            assert hit=={p for p,g in P.items() if i in g} and len(hit)==b
        assert optimum(m,{sum(1<<i for i in g):1 for g in family})==b+1
    return dict(full_solver=6,fractional_families=2)

if __name__=='__main__':
    print(json.dumps(dict(check(),**extra()),sort_keys=True))
