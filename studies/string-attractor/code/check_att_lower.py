"""Independent finite checks. These do not verify an asymptotic or complexity assumption."""
from itertools import combinations, product
from collections import Counter,defaultdict
from random import Random
import json
from attractor_lower import set_encoding, separating_rows, projected_cover, records, bucket, bitcode

s = Counter()
rnd = Random(7284)


def sa_lcp(t):
    """Suffixes by doubling, common prefixes by a linear scan."""
    n = len(t)
    a = list(t)
    p = list(range(n))
    d = 1
    while d<n:
        halves = [(a[i],a[i+d] if i+d<n else -1) for i in range(n)]
        p.sort(key=halves.__getitem__)
        a = [0]*n
        for i,j in zip(p,p[1:]):
            a[j] = a[i] + (halves[i]!=halves[j])
        if a[p[-1]]==n-1:
            break
        d *= 2
    inv = [0]*n
    for k,i in enumerate(p):
        inv[i] = k
    lcp = [0]*n
    h = 0
    for i in range(n):
        r = inv[i]
        if not r:
            h=0
            continue
        j = p[r-1]
        while i+h<n and j+h<n and t[i+h]==t[j+h]:
            h+=1
        lcp[r] = h
        h=max(0,h-1)
    return p,lcp


def missed(t, take):
    """For each compact suffix-tree edge, report exactly its uncovered prefix lengths."""
    n = len(t)
    p,lcp = sa_lcp(t)
    nex = [n+1]*n
    last=n
    for i in range(n-1,-1,-1):
        if take[i]:
            last=i
        nex[i]=last-i+1
    stack = [(0,0,n+1)]
    found = []
    for i in range(n+1):
        cur = lcp[i] if i<n else 0
        j, mn = i,n+1
        while stack[-1][0]>cur:
            h,j,v=stack.pop()
            mn=min(v,mn)
            a=max(stack[-1][0],cur)
            for z in range(a+1,min(mn,h+1)):
                found.append(t[p[j]:p[j]+z])
                assert len(found) <= n*(n+1)//2
        if stack[-1][0]<cur:
            stack.append((cur,j,mn))
        else:
            h,left,v=stack.pop()
            stack.append((h,left,min(v,mn)))
        if i<n:
            assert n-p[i]>=cur
            if n-p[i]>cur:
                stack.append((n-p[i],i,nex[p[i]]))
            else:
                h,left,v=stack.pop()
                stack.append((h,left,min(v,nex[p[i]])))
    assert len(found)==len(set(found))
    return set(found)


def trivial(t,take):
    all_words, yes=set(),set()
    for a in range(len(t)):
        ok=False
        for b in range(a,len(t)):
            ok = ok or take[b]
            w=t[a:b+1]
            all_words.add(w)
            if ok:
                yes.add(w)
    return all_words-yes


def cheap_check():
    for n in range(1,7):
        for t in product((0,1),repeat=n):
            for take in product((0,1),repeat=n):
                assert missed(t,take) == trivial(t,take)
                s["suffix_audit"]+=1


def verify_set(m,G):
    T,W,C,P,colors=set_encoding(m,G)
    n=len(T)
    free=[c==1 for c in C]
    absent=missed(T,free)
    assert absent==set(W), (len(absent),len(W),[len(w) for w in absent-set(W)])
    if n<600:
        assert absent==trivial(T,free)
        s["direct_binary"]+=1
    hits=[set() for _ in range(n)]
    for j,w in enumerate(W):
        start=0
        while True:
            i=T.find(w,start)
            if i<0:
                break
            start=i+1
            for p in range(i,i+len(w)):
                hits[p].add(j)
            s["whole_occurrences"]+=1
    for p,h in enumerate(hits):
        assert free[p] == (not h)
        if p in P:
            f,wt=P[p]
            assert f==h and C[p]==n*n*wt
            s["set_signatures"]+=1
        elif h:
            assert C[p]==n**5
    if len(P)<=10:
        opt, textopt=10**10,10**40
        vals=list(P)
        for mask in range(1<<len(vals)):
            A=set()
            B=set()
            v=cost=0
            for i,p in enumerate(vals):
                if mask>>i&1:
                    f,b=P[p]
                    A.update(f)
                    B.update(hits[p])
                    cost+=C[p]
                    v+=b
            if len(A)==m:
                opt=min(opt,v)
            if len(B)==m:
                textopt=min(textopt,cost)
            s["set_subsets"]+=1
        assert opt*n*n==textopt<n**5
    s["binary_full_texts"]+=1
    s["max_full_length"]=max(s["max_full_length"],n)


def sets():
    for m in range(1,4):
        allsets=[set(a for a in range(m) if (mask>>a)&1) for mask in range(1,1<<m)]
        for mask in range(1,1<<len(allsets)):
            G=[(g,1) for j,g in enumerate(allsets) if (mask>>j)&1]
            if set.union(*(g for g,_ in G))==set(range(m)):
                verify_set(m,G)
    for m in (4,5,6):
        for _ in range(9):
            G=[({j},rnd.randrange(1,8)) for j in range(m)]
            for j in range(6):
                G.append(({i for i in range(m) if rnd.random()<=0.48},rnd.randrange(1,8)))
            verify_set(m,G)
    test=list(combinations(range(4),2))
    verify_set(6,[({j for j,f in enumerate(test) if i in f},1) for i in range(4)])


def probes():
    for q in range(1,9):
        for t in range(1,min(5,q)+1):
            F=separating_rows(q,t)
            for a in combinations(range(q),t):
                assert len({tuple(f[i] for i in a) for f in F})==1<<t
                s["test_domains"]+=1
    for q in range(1,4):
        for proj in product(range(q),repeat=3):
            for t in range(1,5):
                m,C,F=projected_cover([(0,1,proj)],q,t)
                for l in range(1<<len(proj)):
                    for r in range(1<<q):
                        A={proj[i] for i in range(len(proj)) if l>>i&1}
                        B={j for j in range(q) if r>>j&1}
                        cover=all(any(f[i] for i in A) or any(not f[i] for i in B) for f in F)
                        if A&B:
                            assert cover
                        if l.bit_count()+r.bit_count()<=t:
                            assert cover==bool(A&B)
                        s["projection_lists"]+=1


def record_check(d,seed,nrows=None):
    T,pairs,marks,app=records(d,seed,nrows)
    D=d+1
    depth=[Counter(bucket(x,a,D) for x in pairs) for a in range(D+1)]
    if nrows is None:
        assert all(len(f)==2**D and min(f.values())>=32*d for f in depth)
    else:
        assert all(len(f)==2**D for f in depth)
    lower=min(min(f.values()) for f in depth)
    if d<=3:
        # Check LP with an independent scan of all binary factors of bounded length.
        bitweights=[0]*len(T)
        for p in marks:
            bitweights[p:p+3]=[1]*3
        for p in app:
            bitweights[p:p+3]=[lower]*3
        for k in range(1,3*D+1):
            last,weight={},Counter()
            sums=[0]
            for x in bitweights:
                sums.append(sums[-1]+x)
            for i in range(len(T)-k+1):
                w=T[i:i+k]
                weight[w]+=sums[i+k]-sums[max(i,last.get(w,0))]
                last[w]=i+k
            assert min(weight.values())>=lower
            s["lp_factor_rows"]+=len(weight)
    start=0
    for i in marks:
        assert T.find(b'111',start)==i
        start=i+1
    assert T.find(b'111',start)==-1
    for i,(p,(x,y)) in enumerate(zip(marks,pairs)):
        for a in range(d+1):
            w=bitcode(reversed(x[:a]))+b'111'+bitcode(y[:d-a])
            assert T[p-3*a:p+3*(D-a)]==w
            s["aligned_marker_windows"]+=1
    if d<=2:
        for a in range(d+1):
            for v in product((0,1),repeat=d):
                w=bitcode(reversed(v[:a]))+b'111'+bitcode(v[a:])
                expected=[p-3*a for p,z in zip(marks,pairs) if bucket(z,a,d)==v]
                got=[]
                i=T.find(w)
                while i>=0:
                    got.append(i)
                    i=T.find(w,i+1)
                assert got==expected
                s["all_occurrences"]+=len(got)
    s["bounded_texts"]+=1


def main():
    cheap_check()
    sets()
    probes()
    for d in range(1,7):
        record_check(d,182+d)
    print(json.dumps(dict(s),sort_keys=True))

if __name__=="__main__":
    main()
