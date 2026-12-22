"""Independent finite tests of the period inequality and the greedy bound."""
from collections import Counter
from functools import lru_cache
from itertools import product
from periodic import require,greedy,scan


def vocabularies(s,stop):
    """Reachable sets in arbitrary construction order, substring pruning only."""
    letters=frozenset(s)
    level={letters}
    for k in range(stop+1):
        yield level
        if k<stop:
            nxt=set()
            for V in level:
                for x,y in product(V,repeat=2):
                    z=x+y
                    if z in s and z not in V:
                        nxt.add(V|{z})
            level=nxt


def size(s):
    for i,level in enumerate(vocabularies(s,len(s)-1)):
        if any(s in V for V in level):
            return i
    raise RuntimeError("no grammar")


def shortest(s,V):
    dp=[0]+[len(s)]*len(s)
    for i in range(len(s)):
        for z in V:
            if s.startswith(z,i):
                j=i+len(z)
                if dp[i]+1<dp[j]:
                    dp[j]=dp[i]+1
    return dp[-1]


def words(sigma,limit):
    for n in range(2,limit+1):
        for letters in product(sigma,repeat=n):
            yield ''.join(letters)


def exact_table(u):
    table=[]
    for level in vocabularies(u,len(u)-1):
        val=min(shortest(u,V) for V in level)
        table.append(val)
        if val==1:
            return table
    raise RuntimeError("no parse")


def test_vocabs():
    c=Counter()
    for sigma,limit in [('01',7),('012',5)]:
        for u in words(sigma,limit):
            if u[-1]+u[0] in u:
                continue
            c['periods']+=1
            target=exact_table(u)
            h=len(target)-1
            require(size(u)==h,'singleton threshold')
            for r in (2,3,5):
                s=u*r
                for k,level in enumerate(vocabularies(s,h-1)):
                    c['budgets']+=1
                    c['vocabularies']+=len(level)
                    L=min(shortest(s,V) for V in level)
                    require(L==r*target[k] and L>=r*(h-k+1),(u,h,r,k,L))
                    c['linear_tight']+=int(L==r*(h-k+1))
    return dict(sorted(c.items()))


@lru_cache(None)
def trees(n):
    if n==1:
        return (None,)
    return tuple((x,y) for m in range(1,n) for x in trees(m) for y in trees(n-m))


@lru_cache(None)
def forests(n):
    if n==0:
        return ((),)
    return tuple((root,)+rest for m in range(1,n+1) for root in trees(m)
                 for rest in forests(n-m))


def inspect(s,n,forest,c):
    """Label each whole subtree structurally. Clip all nodes to every period."""
    records=[]
    def visit(tree,pos):
        if tree is None:
            return pos+1,s[pos]
        mid,x=visit(tree[0],pos)
        end,y=visit(tree[1],mid)
        label=(x,y)
        records.append((pos,mid,end,label))
        return end,label
    stops=[]
    pos=0
    for root in forest:
        pos,_=visit(root,pos)
        stops.append(pos)
    require(pos==len(s),"forest length")
    c['forests']+=1
    for start in range(0,len(s),n):
        end=start+n
        by_label={}
        c['clipped_periods']+=1
        for x,y,z,label in records:
            if start<y<end:
                c['joins']+=1
                clipped=x<start or z>end
                c['crossing']+=int(clipped)
                if label in by_label:
                    require(not (clipped or by_label[label]),(s,start,x,y,z))
                    c['reused']+=1
                by_label[label]=clipped
        gaps=sum(start<t<end for t in stops)
        require(len(by_label)+gaps>=known_size(s[:n]),"bad restriction")


@lru_cache(None)
def known_size(s):
    return size(s)


def test_shapes():
    c=Counter()
    # All full ordered binary forests, over the indicated marked words.
    for sigma,limit,repeats in [('01',4,(2,)),('012',3,(2,)),('01',3,(3,))]:
        for u in words(sigma,limit):
            if u[-1]+u[0] in u:
                continue
            for r in repeats:
                s=u*r
                for f in forests(len(s)):
                    inspect(s,len(u),f,c)
    return dict(sorted(c.items()))


def test_after_threshold():
    c=Counter()
    for u in words('01',4):
        if u[-1]+u[0] in u:
            continue
        base=exact_table(u)
        h=len(base)-1
        for r in (2,3,4,5):
            rep=u*r
            unary=exact_table('a'*r)
            actual=exact_table(rep)
            expect=[x*r for x in base[:-1]]+unary
            require(actual==expect,(u,r,actual,expect))
            c['powers']+=1
            c['budgets']+=len(actual)
            c['at_or_after']+=len(actual)-h
    return dict(sorted(c.items()))


def full_counterexample():
    w="01011011011010"
    states={w}
    profile=[len(w)]
    # Each productive rule introduces a new name. No letter names repeat.
    for fresh in "ABCDEFG":
        states={s.replace(p,fresh) for s in states
            for p in {s[i:i+2] for i in range(len(s)-1)}}
        profile.append(min(map(len,states)))
    require(profile==[14,9,6,5,4,3,2,1],"one-period optimum")
    s=w*4
    for p,c in zip(("00","10","A1","BB"),"XABC"):
        s=s.replace(p,c)
    require(len(s)==14<4*profile[4],"full-merge exception")
    return (profile,s)


def test_boundary():
    w='010000000'
    require(size(w)==6,"rotated block size")
    s=tuple(map(int,w*4))
    for i,pair in enumerate([(0,0),(2,2),(3,3),(1,4)],2):
        s=scan(s,pair,i)
    require(len(s)==8 and 8<1+4*(6-4),"wrap hypothesis")
    return (6,4,len(s))


def test_greedy():
    c=Counter()
    for bits in words('01',10):
        todo=[(tuple(bits),())]
        seen=set()
        n=len(bits)
        while todo:
            s,history=todo.pop()
            key=(s,len(history))
            if key in seen:
                continue
            seen.add(key)
            k=len(history)
            c['prefixes']+=1
            pairs=list(zip(s,s[1:]))
            require(len({x+y for x,y in pairs})==len(set(pairs)),"ambiguous pair")
            if k:
                for m in range(1,n+1):
                    a=(len(s)-1)*k*(m+1)
                    b=2*n*k+2*n*((1<<(m+1))-4)*(m+1)
                    require(a<=b,(bits,s,m,k))
                    c['bounds']+=1
            if not pairs:
                continue
            # Check each counting convention separately, including all ties.
            raw=Counter(pairs)
            actual={}
            choices={}
            for x,y in sorted(set(pairs)):
                t=[]
                j=0
                while j<len(s):
                    if j+1<len(s) and s[j]==x and s[j+1]==y:
                        t.append(x+y)
                        j+=2
                    else:
                        t.append(s[j])
                        j+=1
                choices[(x,y)]=tuple(t)
                actual[(x,y)]=len(s)-len(t)
            # Even switching conventions at any step preserves the bound.
            for pair,t in choices.items():
                if raw[pair]==max(raw.values()) or actual[pair]==max(actual.values()):
                    c['moves']+=1
                    todo.append((t,history+(pair,)))
        for mode in (False,True):
            rules,s=greedy(bits,n,mode)
            require(len(s)==1 and len(rules)<=n-1,"greedy completion")
            c['runs']+=1
    return dict(sorted(c.items()))


if __name__=='__main__':
    print('Counterexample (size, rules, tokens):',test_boundary(),flush=True)
    print('Ordered forests:',test_shapes(),flush=True)
    print('Shortest parses:',test_vocabs(),flush=True)
    print('Power identity:',test_after_threshold(),flush=True)
    print('Full exception:',full_counterexample(),flush=True)
    print('Greedy:',test_greedy(),flush=True)
    print('All structural checks passed.')

