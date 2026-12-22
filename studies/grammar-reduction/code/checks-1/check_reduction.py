"""Independent decoder, small exhaustive runs, forced and adversarial overlaps."""

from collections import Counter,defaultdict
from itertools import product
import json
from random import Random

from reduction import Band,Builder,Hierarchy,Limits,construct,cost,height,best
from check_periods import canonical

rng = Random(281901)
stats = Counter()


def decode(rules,original,run):
    result = []
    length = 0
    for t,(row,m) in enumerate(rules):
        assert row and m>=1
        if m>1:
            assert run and len(row)==1
        assert all(x<t for x in row)
        word = []
        for x in row:
            word.extend([~x] if x<0 else result[x])
        result.append(word*m)
        assert len(result[-1])<=len(original)
        length += len(row) if m==1 else 2
    assert result[-1]==list(original) and length==cost(rules)


def expansion(H,b,lim,run,force=None):
    out,G,bands = construct(H,b,lim,run,force)
    decode(out,H.T,run)
    assert cost(out)<=sum(G.charges.values())
    stats["outputs"]+=1
    stats["ordinary" if not run else "rlslp"]+=1
    stats["bands"]+=len(bands)
    stats.update(G.stats)
    return bands


def audit_projection(H,required):
    seen = {}
    byclass = defaultdict(set)
    for t in range(1,len(H.layers),2):
        j=t//2
        child,inter = H.layers[t-1:t+1]
        for a,b,v in inter.ranges():
            l,r = child.ids[a],child.ids[b]
            e=r-l
            if e<required:
                continue
            base = child.a[l]
            p = child.c[l+1]-a
            raw = bytes(H.T[a:a+p])
            key = canonical(raw)
            assert key and raw*e==bytes(H.T[a:b])
            assert H.s[j]>=p*H.den[j] and H.s[j]<=18*p*H.den[j]
            assert seen.setdefault((key,j),base)==base
            byclass[key].add(j)
            x,y = a,b
            while x>0 and H.T[x-1]==H.T[x-1+p]:
                x-=1
            while y<H.n and H.T[y]==H.T[y-p]:
                y+=1
            assert a-x<H.rad[j]+p and y-b<H.rad[j]+p
            assert e*p<=y-x<=(e+218)*p
            stats["projected_runs"]+=1
            stats["offset_extensions"]+=int(x<a or y>b)
    assert all(len(times)<=9 for times in byclass.values())


def audit_ends(H,b,lim):
    """Test all words between fine cuts in every small coarse block."""
    for lo in range(0,height(H.n,b),b):
        G=Builder()
        fine=H.layers[2*lo]
        names = {v:G.add(tuple(-1-c for c in H.T[l:r]),1,"seed")
                 for l,r,v in fine.ranges()}
        M=Band(H,lo,lo+b,G,names,lim)
        M.body_rows()
        tests=[]
        for v,(x,y,_) in M.rows.items():
            if fine.c[y]-fine.c[x]>M.cap:
                continue
            if y-x<=lim.c*3 or y-x>18:
                continue
            m=y-x-2*lim.c
            u,v0=x+lim.c,y-lim.c
            for j in range(1,m+1):
                M.refs.setdefault((0,fine.a[u:u+j]),(fine.c[u],fine.c[u+j]))
                M.refs.setdefault((1,fine.a[v0-j:v0]),(fine.c[v0-j],fine.c[v0]))
            for p in range(m+1):
                for q in range(max(0,m-p-lim.c),m+1):
                    tests.append((x,y,p,q))
        M.initialize({}, {})
        for key,edge in M.edges.items():
            f=edge.fine
            for t in range(M.a,M.b+1):
                layer=edge.layers[t]
                L,E=edge.L,edge.E
                j=t//2
                for k,z in enumerate(layer.c):
                    if z<L or z>E:
                        continue
                    near=(z-L)*H.den[j]<=10*H.s[j]
                    end=(E-z)*H.den[j]<=24*lim.k*H.s[j]
                    pred=k+1<len(layer.c) and (E-layer.c[k+1])*H.den[j]<24*lim.k*H.s[j]
                    if near or end or pred:
                        assert z in edge.built
                        value=edge.take(f.ids[z]-f.ids[L])
                        l,r=(H.n-z,H.n-L) if edge.flip else (L,z)
                        assert G.value(value)==H.T[l:r]
                        stats["checked_ends"]+=1
        for x,y,p,q in tests:
            M.assemble(x,y,p,q)
            stats["all_splits"]+=1


def exhaustive():
    for n in range(1,9):
        for text in product((0,1),repeat=n):
            H=Hierarchy(text,12)
            for b in (2,5):
                for run in (False,True):
                    expansion(H,b,Limits(3,3,int(b==2)),run)
            if n<=6:
                audit_ends(H,4,Limits(3,3,0))
            stats["binary_words"]+=1


def random_trials():
    for k in range(70):
        n=rng.randrange(20,170)
        alphabet=rng.choice((2,3,6,16))
        T=[rng.randrange(alphabet) for _ in range(n)]
        if k%3==0:
            a=rng.randrange(n//2)
            span=rng.randrange(1,8)
            T[a:a+span]=T[a:a+span]*rng.randrange(3,15)
        policy=("exact","random","sorted","reverse")[k%4]
        H=Hierarchy(T,30,policy,seed=k)
        lim=Limits(4,3,k%3)
        for b in (3,7):
            expansion(H,b,lim,k%2==0)
        expansion(H,13,lim,k%2==1,lambda w:(len(w),len(w)))
        if k<20:
            audit_ends(H,6,lim)
        stats["random_texts"]+=1


def adversarial():
    for w in (b"a",b"ab",b"abc",b"abbbb",b"babcabca",b"aaaaaabb"):
        k=1150
        # Old and new phases, separated by symbols also inside the motif.
        cut=len(w)//2
        T=b"xx"+w[cut:]+w*k+w[:cut]+b"yy"+w*(k+12)+b"x"
        H=Hierarchy(T,30,"exact")
        audit_projection(H,1024)
        for run in (False,True):
            expansion(H,5,Limits.standard(5),run)
            expansion(H,26,Limits(4,3,2),run,lambda w:(len(w),len(w)))
        stats["large_motif_cases"]+=1
    for T in (bytes(range(231)),b"abc"*595,b"xy"+b"a"*931+b"z",
              bytes([0,1,0,0,1,1,0])*153+b"aa",
              b"q"*43+b"ab"*380+b"p"*54,
              b"q"+bytes(range(235))*3+b"st",
              b"0"*9+b"1234"*53+b"5"*53+b"1234"*213+b"6"*5):
        for policy in ("random","sorted"):
            H=Hierarchy(T,32,policy)
            for cut in (0,1,9):
                for shape in ((1,1),(1,2),(2,1)):
                    def choose(w):
                        m=len(w)
                        return m//shape[0],m//shape[1]
                    expansion(H,21,Limits(3,3,cut),bool(cut),choose)
    # Test equal dictionary strings in many different larger contexts.
    for k in (3,6,12):
        seed=bytes(rng.randrange(5) for _ in range(113))
        parts=[]
        for j in range(k):
            parts.extend([bytes([10+j])*14,seed,bytes([10+k+j])*17])
        T=b"".join(parts)
        H=Hierarchy(T,30,"random",k)
        for b in (6,11):
            expansion(H,b,Limits(3,3,0),True,lambda w:(len(w),len(w)))
    # Standard constants, small texts. An end-to-end run with all strides.
    for T in (b"a",b"abba",b"abacababa",b"x"*1024):
        for run in (False,True):
            s,b,out=best(T,run)
            decode(out,T,run)
            assert s==cost(out)
            stats["best_stride_tests"]+=1
    for tag in ("bridges","snapped","high_requests","long_groups","oversize","small_overlap",
                "projected_runs","partial_powers","all_splits","checked_ends"):
        assert stats[tag]>0,tag


if __name__=="__main__":
    exhaustive()
    random_trials()
    adversarial()
    print(json.dumps(dict(sorted(stats.items())),indent=2))
