"""Exhaustive small tests of the forest to interval exchange reduction. Zero-based."""
from bisect import bisect_left
from itertools import product
from collections import Counter

def compile_pieces(n,phrases):
    # triples are (left endpoint, length, source or None for singleton roots).
    # Events 0..n-1 enter. Events n..2*n-1 leave.
    updates=[]
    pieces=[]
    delta={}
    tail=0
    for j,(x,l,s) in enumerate(phrases):
        assert x==tail and l>0
        tail=x+l
        if s is None:
            assert l==1
            pieces.append((n+x,n+x+1,x))
        else:
            assert 0<=s<=n-l and x!=s
            delta[j]=x-s
            updates.extend([(s,1,j),(s+l,0,j)])
    assert tail==n
    left,right=-1,len(phrases)
    live=[left,right]
    opened={(left,right):0}
    def finish(a,b,t):
        k=opened.pop((a,b))
        if t>k:
            d=0 if a==left else n+delta[a]
            f=n if b==right else delta[b]
            pieces.append((k+d,t+d,k+f))
    for t,add,j in sorted(updates):
        i=bisect_left(live,j)
        a=live[i-1]
        if add:
            b=live[i]
            finish(a,b,t)
            opened[a,j]=opened[j,b]=t
            live.insert(i,j)
        else:
            b=live[i+1]
            finish(a,j,t)
            finish(j,b,t)
            opened[a,b]=t
            del live[i]
    assert live==[left,right]
    finish(left,right,n)
    assert not opened and len(pieces)<=len(phrases)+2*len(delta)+1
    return sorted(pieces)

def all_parses(n,i=0):
    if i==n:
        yield ()
        return
    for p in all_parses(n,i+1):
        yield ((i,1,None),)+p
    for l in range(1,n-i+1):
        for s in range(0,n-l+1):
            if s!=i:
                for p in all_parses(n,i+l):
                    yield ((i,l,s),)+p

def check(n,phrases):
    edges=[[] for _ in range(n)]
    roots=[]
    for x,l,s in phrases:
        if s is None:
            roots.append(x)
        else:
            for j in range(l):
                edges[s+j].append(x+j)
    exp=[-1]*(2*n)
    def walk(x):
        yield x
        for y in edges[x]:
            yield from walk(y)
        yield x+n
    for r in roots:
        seq=list(walk(r))
        for a,b in zip(seq,seq[1:]+seq[:1]):
            exp[a]=b
    if -1 in exp:
        return None
    pieces=compile_pieces(n,phrases)
    got=[]
    for i,j,k in pieces:
        assert i==len(got)
        got.extend(range(k,k+j-i))
    assert got==exp,(phrases,got,exp)
    return len(pieces)

if __name__=='__main__':
    count=Counter()
    for n in range(1,8):
        for p in all_parses(n):
            k=check(n,p)
            if k is None:
                count['invalid']+=1
                continue
            count['valid']+=1
            count['arcs']+=2*n
            count['pieces']+=k
            count['forward_only']+=all(s is None or s<x for x,l,s in p)
            count['overlap']+=any(s is not None and abs(x-s)<l for x,l,s in p)
            count['isolated_root']+=any(s is None and all(t is None or not t<=x<t+m for _,m,t in p) for x,l,s in p)
    print(dict(count))
