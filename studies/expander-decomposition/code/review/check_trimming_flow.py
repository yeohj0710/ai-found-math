# independent implementation of Lemma 7 + exhaustive verification of its conclusions
import random, math, itertools, time
def trim(N,edges,w,K,b):
    n=sum(w); lg=math.ceil(math.log2(2*n)); l=lg+1; sc=16*l
    hs=(1+2*K*16*l)*lg+1
    Y=set(range(N)); U=set(); rem=[]
    for j in range(l):
        inc={v:[] for v in Y}; a={v:b[v] for v in Y}
        for i,(u,v) in enumerate(edges):
            if u==v: continue
            if u in Y and v in Y: inc[u].append((v,i,1)); inc[v].append((u,i,-1))
            elif u in Y: a[u]+=K
            elif v in Y: a[v]+=K
        cap=K*sc; f=[0]*len(edges); h={v:0 for v in Y}
        g={v:sc*a[v]-(4*l+4*j)*w[v] for v in Y}
        res=lambda i,s: cap-s*f[i]
        for st in Y:
            while g[st]>0 and h[st]<hs:
                path=[];cur=st
                while True:
                    if g[cur]<0:
                        assert h[cur]==0
                        for (p,q,i,s) in path: f[i]+=s
                        g[st]-=1;g[cur]+=1;break
                    nx=None
                    for q,i,s in inc[cur]:
                        if h[q]==h[cur]-1 and res(i,s)>0: nx=(cur,q,i,s);break
                    if nx: path.append(nx);cur=nx[1];continue
                    # gap jump: raise to the least height with a downhill arc (same as repeated +1)
                    m=[h[q]+1 for q,i,s in inc[cur] if res(i,s)>0]
                    h[cur]=min([hs]+m) if cur==st else h[cur]+1
                    if not path: break
                    cur=path.pop()[0]
        q=sum(x for x in g.values() if x>0)
        if q==0: return Y,U,rem,j
        best=None
        lv=sorted(set(h.values())|{x+1 for x in h.values()})
        for i in lv:
            if not 1<=i<=hs: continue
            S={v for v in Y if h[v]>=i}
            if not S: continue
            assert sum(g[v] for v in S)==q
            rho=sum(res(k,s) for v in S for (z,k,s) in inc[v] if z not in S)
            if rho<=sum(w[v] for v in S): best=S;break   # nu*16l=1
        assert best is not None
        rem.append(sum(w[v] for v in best)); Y-=best; U|=best
    raise AssertionError("too many attempts")
rng=random.Random(11); stat={}; t0=time.time(); worst=9e9; worstb=9e9; n_run=0
while time.time()-t0<45:
    N=rng.randint(3,8); K=rng.randint(1,3)
    dens=rng.choice([.3,.6,1])
    E=[(i,j) for i in range(N) for j in range(i) for _ in range(rng.randint(1,3)) if rng.random()<dens]
    d=[0]*N
    for u,v in E: d[u]+=1;d[v]+=1
    w=[max(1,d[v])+(rng.choice([0,0,1,2]) if rng.random()<.8 else rng.randint(0,20)) for v in range(N)]
    if rng.random()<.9: w[0]+=rng.randint(0,900)
    W=sum(w)
    B=W//64
    b=[0]*N
    # greedy minimal allowance satisfying the hypothesis
    masks=range(1,1<<N); cut=[0]*(1<<N); ws=[0]*(1<<N)
    for m in masks:
        ws[m]=sum(w[v] for v in range(N) if m>>v&1)
        cut[m]=sum((m>>u&1)!=(m>>v&1) for u,v in E)
    order=sorted((m for m in masks if 2*ws[m]<=W),key=lambda m:bin(m).count('1'))
    for m in order:
        need=ws[m]-K*cut[m]-sum(b[v] for v in range(N) if m>>v&1)
        if need>0:
            b[rng.choice([v for v in range(N) if m>>v&1])]+=need
    if sum(b)>B: continue
    # spread leftover allowance at random
    for _ in range(rng.randint(0,B-sum(b))): b[rng.randrange(N)]+=1
    Y,U,rem,j=trim(N,E,w,K,b); n_run+=1
    wu=sum(w[v] for v in U); c=sum((u in U)!=(v in U) for u,v in E); bu=sum(b[v] for v in U)
    assert wu*8<=W and wu/8+K*c<=bu+1e-9
    for x,y in zip(rem,rem[1:]): assert 3*y<=x
    Yl=sorted(Y); my=sum(1<<v for v in Yl); wy=sum(w[v] for v in Yl)
    for r in range(1,len(Yl)):
        for S in itertools.combinations(Yl,r):
            S=set(S); cc=sum(u in Y and v in Y and ((u in S)!=(v in S)) for u,v in E)
            mn=min(sum(w[v] for v in S),wy-sum(w[v] for v in S))
            assert 4*K*cc>=mn; worst=min(worst,4*K*cc/mn)
    stat[(len(rem))]=stat.get(len(rem),0)+1
print("runs",n_run,"by number of removals",stat,"tightest 4K*cut/mass",worst)
