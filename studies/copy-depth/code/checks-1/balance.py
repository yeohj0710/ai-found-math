"""Reference implementation. Arrays are expanded for ease of inspection.
Integer positions are zero-based. A None target represents a literal."""
from collections import Counter
from contour import compile_pieces

def cycles(p):
    seen=bytearray(len(p))
    for start in range(len(p)):
        if seen[start]: continue
        a=[]
        x=start
        while not seen[x]:
            a.append(x)
            seen[x]=1
            x=p[x]
        assert x==start
        yield a

def induced(p,keep):
    out=[None]*len(p)
    for c in cycles(p):
        a=[x for x in c if keep[x]]
        for j,x in enumerate(a):
            out[a[j-1]]=x
    return out

def contour(n,phrases):
    """First return of the doubled contour on the entries."""
    p=[]
    for i,j,k in compile_pieces(n,phrases):
        assert len(p)==i
        p.extend(range(k,k+j-i))
    roots={i for i,l,s in phrases if s is None}
    assert all(sum(x in roots for x in c)==1 for c in cycles(p))
    return induced(p,[x<n for x in range(2*n)])[:n],roots

def near(n,cuts):
    dist=[n]*n
    for x in cuts: dist[x]=0
    for x in range(1,n): dist[x]=min(dist[x],dist[x-1]+1)
    for x in range(n-2,-1,-1): dist[x]=min(dist[x],dist[x+1]+1)
    return dist

def longest(a,r):
    # Longest prefix with any period <= r. Use all prefix matches.
    l=u=0
    n=len(a)
    z=[0]*n
    for i in range(1,min(n,r+1)):
        k=0 if i>=u else min(u-i,z[i-l])
        while i+k<n and a[k]==a[i+k]: k+=1
        z[i]=k
        if i+k>u: l,u=i,i+k
    return max((i+(z[i] if i<n else 0),i) for i in range(1,min(r,n)+1))

def validate(word,dst):
    n=len(word)
    depth=[-1]*n
    for x in range(n):
        path=[]
        while depth[x]==-1 and dst[x] is not None:
            y=dst[x]
            assert 0<=y<n and word[x]==word[y]
            depth[x]=-2
            path.append(x)
            x=y
        if dst[x] is None: depth[x]=0
        assert depth[x]>=0,('cycle',x)
        for y in reversed(path):
            depth[y]=depth[x]+1
            x=y
    return depth

def compress(dst):
    out=[]
    for i,x in enumerate(dst):
        if x is not None and out and out[-1][2] is not None and x==out[-1][2]+out[-1][1]:
            a,l,b=out[-1]
            out[-1]=(a,l+1,b)
        else:
            out.append((i,1,x))
    return out

def balance(word,p,roots,widths,fast=False,stats=None):
    """widths[0] is the full radius. In fast mode spend one jump per layer.
    Otherwise allow multiple steps in exchange for O(k) phrases per layer."""
    if stats is None: stats=Counter()
    n=len(p)
    assert n==len(word) and n and widths[0]>=widths[-1]>=1
    cs=list(cycles(p))
    assert all(any(x in roots for x in a) for a in cs)
    assert all(word[x]==word[y] for x,y in enumerate(p))
    cuts={0}|set(roots)|{i for i in range(1,n) if p[i]!=p[i-1]+1}
    cuts.update(range(0,n,widths[0]))
    k=len(cuts)
    dist=near(n,cuts)
    # next visit to a cut, including the site itself
    to=[None]*n
    for c in cs:
        a=next(x for x in c if x in cuts)
        for x in reversed(c+c):
            if x in cuts: a=x
            to[x]=a
        # second pass reaches a cut for every position, independent of start
    dst=[None]*n
    bound=0
    piecebudget=len([x for x in range(n) if dist[x]<widths[-1]])
    for d,r in zip(widths,widths[1:]):
        assert d>r
        B=(d+r-1)//r
        active=[v<d for v in dist]
        small=[v<r for v in dist]
        P=induced(p,active)
        done=bytearray(small)
        ans=[None]*n
        # Assign a direct translation into the smaller neighborhood.
        def direct(l,u):
            for a in range(l,u,r):
                e=min(u,a+r)
                # use first hit among all trajectories (by time)
                x=min(range(a,e),key=steps.__getitem__)
                shift=to[x]-x
                for j in range(a,e):
                    if done[j]: continue
                    t=j+shift
                    assert 0<=t<n and small[t] and word[j]==word[t]
                    ans[j]=t
                    done[j]=1
        steps=[0]*n
        for c in cs:
            h=0
            for x in reversed(c+c):
                h=0 if x in cuts else h+1
                steps[x]=h
        parts=0
        i=0
        while i<n:
            if not active[i] or small[i]:
                i+=1
                continue
            j=i+1
            while j<n and active[j] and not small[j] and j<i+d and (fast or P[j]==P[j-1]+1):
                j+=1
            parts+=1
            if fast: direct(i,j)
            else:
                L,pL=longest(word[i:j],r)
                R,pR=longest(word[i:j][::-1],r)
                direct(i,min(j,i+r))
                direct(max(i,j-r),j)
                for x in range(i,j):
                    if done[x]: continue
                    if x<i+L: y=x-(r//pL)*pL
                    elif x>=j-R: y=x+(r//pR)*pR
                    else: continue
                    assert word[x]==word[y]
                    ans[x]=y
                    done[x]=1
                    stats['periodic_steps']+=1
            i=j
        stats['pieces_in_layers']+=parts
        assert parts<=8*k
        centers=0
        if not fast:
            pack=[]
            for c in cs:
                a=[x for x in c if active[x]]
                base=next(j for j,x in enumerate(a) if small[x])
                order=a[base:]+a[:base]
                run=0
                for j,x in enumerate(order):
                    run=0 if done[x] else run+1
                    if run==2*B+1:
                        m=order[j-B]
                        assert 0<=m-r and m+r<n
                        assert all(active[y] and not small[y] for y in range(m-r,m+r+1))
                        pack.extend(order[j-B:j+1])
                        direct(m-r,m+r+1)
                        centers+=1
                        # Recheck the at most B sites after the new middle
                        run=0
                        for y in order[j-B+1:j+1]: run=0 if done[y] else run+1
            pack.sort()
            assert all(x+r<y for x,y in zip(pack,pack[1:])),(p,word,d,r,pack)
            assert centers<=3*k
            stats['centers']+=centers
            stats['packed_visits']+=len(pack)
        for x in range(n):
            if active[x] and not small[x]:
                assert dst[x] is None
                if not done[x]:
                    assert not fast
                    ans[x]=P[x]
                    stats['induced_steps']+=1
                dst[x]=ans[x]
        heights=validate(word,ans)
        limit=1 if fast else 4*B+2
        assert max(heights)<=limit
        stats['max_layer_depth']=max(stats['max_layer_depth'],max(heights))
        stats['layers']+=1
        bound+=limit
        piecebudget+=8*k*B if fast else 72*k
    assert all((dst[x] is None)==(dist[x]<widths[-1]) for x in range(n))
    actual=validate(word,dst)
    triples=compress(dst)
    assert max(actual)<=bound and len(triples)<=piecebudget
    return triples,actual
