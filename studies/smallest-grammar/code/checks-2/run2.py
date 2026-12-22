import sys,random,time,math;sys.path.insert(0,'code')
from mine import *
mode=sys.argv[1];rng=random.Random(int(sys.argv[2]));t0=time.time()
def sais(T):
    import numpy as np
    n=len(T);r=np.unique(np.array(T),return_inverse=True)[1].astype(np.int64);k=1
    while True:
        r2=np.full(n,-1,np.int64);r2[:n-k]=r[k:] if k<n else r2[:0]
        key=(r+0)*(n+2)+(r2+1);sa=np.argsort(key,kind='stable');ks=key[sa]
        nr=np.zeros(n,np.int64);nr[sa]=np.concatenate([[0],np.cumsum(ks[1:]!=ks[:-1])]);r=nr
        if r.max()==n-1:break
        k*=2
    sa=sa.tolist();rk=[0]*n
    for i,p in enumerate(sa):rk[p]=i
    lcp=[0]*n;h=0
    for i in range(n):
        if rk[i]:
            j=sa[rk[i]-1]
            while i+h<n and j+h<n and T[i+h]==T[j+h]:h+=1
            lcp[rk[i]]=h
            if h:h-=1
        else:h=0
    return sa,lcp
def is_attractor(T,M):
    n=len(T);sa,lcp=sais(T);nx=[0]*(n+1);nx[n]=10**9
    M=set(M)
    for i in range(n-1,-1,-1):nx[i]=i if i in M else nx[i+1]
    dist=[nx[i]-i for i in range(n)];edges=0
    # stack of [depth,min]; closing a node checks min<=parent depth
    st=[[0,10**9]]
    for i in range(n+1):
        l=lcp[i] if i<n and i>0 else 0
        cur=None
        while st[-1][0]>l:
            d,m=st.pop()
            par=max(l,st[-1][0])
            edges+=1
            if m>par:return False,edges
            if st[-1][0]<l:st.append([l,m])
            else:st[-1][1]=min(st[-1][1],m)
        if i<n:
            leaf=n-sa[i];
            if st[-1][0]<leaf:st.append([leaf,dist[sa[i]]])
            else:st[-1][1]=min(st[-1][1],dist[sa[i]])
    return True,edges
def delta(T):
    n=len(T);sa,lcp=sais(T);h=[0]*(n+2)
    for i in range(1,n):h[lcp[i]]+=1
    ge=0;best=0;c=[0]*(n+2)
    for k in range(n,0,-1):
        ge+=h[k];best=max(best,(n-k+1-ge)/k)
    return best
def family(r,H,rng):
    M=4**(r+2);q=[rng.randrange(4**i,2*4**i) for i in range(1,r+1)]
    def W(q):
        w=[0]*4+[1,1]
        for x in q:w+=[0]*x+[1]
        return w+[0]*(M-len(w))
    a=W(q);b=W([q[0]^1]+q[1:]);lv=[[0]]
    for _ in range(H):lv.append([y for x in lv[-1] for y in (b if x else a)])
    return M,a,b,lv
if mode=='low':
    for r,H in((1,2),(1,3),(2,2),(3,1),(3,2) if 0 else (2,1)):
        for rep in range(3 if (r,H)!=(1,3) else 1):
            M,a,b,lv=family(r,H,rng);T=lv[H];n=len(T);R=64*(r+1);TR=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,1,0)]
            # route paths: list of tile index per path
            paths=[0]*(6*R);ctx=None
            for h in range(H):
                par=lv[h];ch=lv[h+1];C=(a,b);use=defaultdict(list)
                if h==0: allp=list(range(6*R))
                else:
                    for i,x in enumerate(paths):use[(par[x-1],par[x],par[x+1])].append(i)
                    assert all(len(use[t])==R for t in TR) and set(use)<=set(TR)
                sel={}
                def take(cond,child):
                    if h==0:i=allp.pop()
                    else:
                        for t in TR:
                            if cond(t) and use[t]:i=use[t].pop();break
                        else:raise AssertionError('no path')
                    sel[i]=paths[i]*M+child
                for c in ((0,) if h==0 else (0,1)):
                    w=C[c];S=set()
                    for i,x in enumerate(w):
                        if x:
                            assert 0<i<M-1
                            for z in(i-1,i,i+1):S.add((z,i))
                        elif i and not w[i] and (i==1 or w[i-2]==1) and w[i-1]==0:S.add((i,-1))
                    for z,_ in S:take(lambda t:t[1]==c,z)
                if h:
                    for x in(0,1):
                        for y in(0,1):
                            take(lambda t:t[1]==x and t[2]==y,M-1);take(lambda t:t[0]==x and t[1]==y,0)
                    for t0_ in TR:take(lambda t:t==t0_,M//2)
                need={t:R for t in TR}
                for i,x in sel.items():need[(ch[x-1],ch[x],ch[x+1])]-=1
                assert min(need.values())>=0
                rest=[i for i in range(6*R) if i not in sel]
                internal=[{t:next(i for i in range(1,M-1) if (w[i-1],w[i],w[i+1])==t) for t in TR} for w in C]
                for t in TR:
                    for _ in range(need[t]):
                        i=rest.pop();sel[i]=paths[i]*M+internal[par[paths[i]]][t]
                assert not rest;paths=[sel[i] for i in range(6*R)]
            S=set(paths);ok,e=is_attractor(T,S)
            # control: drop the sites outside the first quarter
            bad,_=is_attractor(T,{x for x in S if x<n//4*1 and x%2==0})
            d=delta(T);print('r',r,'H',H,'n',n,'sites',len(S),'<=',6*R,'attractor',ok,'edges',e,'control',bad,'delta',round(d,2),'gaps/2',r/2)
            assert ok
            # alignment
            for h in range(H+1 if n<70000 else 0):
                p=M**h
                if 3*p>n:break
                seen={};L=3*p
                import hashlib
                bs=bytes(T);step=1 if n*L<4e8 else 7
                for i in range(0,n-L+1,step):
                    k=hash(bs[i:i+L]);
                    if k in seen:assert seen[k]==i%p,(h,i)
                    else:seen[k]=i%p
if mode=='cover':
    worst=0;cnt=0;pw=0;npw=0;miss=0
    while time.time()-t0<45:
        # random binary DAG grammar
        e=[[0],[1]];ch=[None,None]
        for _ in range(rng.randrange(3,26)):
            a=rng.choice([len(e)-1,rng.randrange(len(e))]);b=rng.choice([len(e)-1,rng.randrange(len(e)),0])
            if rng.random()<.5:a,b=b,a
            if len(e[a])+len(e[b])>1500:continue
            e.append(e[a]+e[b]);ch.append((a,b))
        T=e[-1];n=len(T);reach={len(e)-1}
        for v in range(len(e)-1,-1,-1):
            if v in reach and ch[v]:reach|=set(ch[v])
        g=len(reach);bs=bytes(T);L=lambda v:len(e[v])
        for B,C,a in((2,16,0),(2.25,1,2),(5,1,2)):
            tot=0;s=1
            while s<=n:
                H=C*B**a*s;Ls=set()
                for v in reach:
                    if s<=L(v)<=H:Ls.add(bytes(e[v]))
                for side in(0,1):
                    big=[v for v in reach if L(v)>H];nxt={}
                    for v in big:
                        x,y=ch[v] if side==0 else ch[v][::-1]
                        nxt[v]=(x,0) if L(x)>H else ((y,L(x)) if L(y)>H else None)
                    dist={}
                    def dd(v):
                        z=0;
                        while nxt[v]:z+=nxt[v][1];v=nxt[v][0]
                        return z
                    order=sorted(big,key=dd,reverse=True);mk={v for v in big if not nxt[v]}
                    for v in order:
                        z=0;x=v;ok=x in mk
                        while not ok and nxt[x] and z+nxt[x][1]<s:
                            z+=nxt[x][1];x=nxt[x][0];ok=x in mk
                        if not ok:mk.add(x)
                    for v in mk:Ls.add(bytes(e[v][:int(H)] if side==0 else e[v][-int(H):]))
                tot+=len(Ls);big=b'\xff'.join(Ls);sc=math.ceil(s)-1
                for _ in range(12):
                    m=rng.randrange(1,min(n,int(H))+1);p=rng.randrange(n-m+1);x=bs[p:p+m]
                    def one(y): return len(y)<=sc or y[sc:] in big or y[:len(y)-sc] in big
                    f=one(x) or any(one(x[:q]) and one(x[q:]) for q in range(1,m))
                    assert f;cnt+=1
                s*=B
            worst=max(worst,tot/g)
        # Lemma 9: exponents of run bases
        P=Parts(T,rng,40);mx={}
        inv={v:k for k,v in P.names.items()}
        for j,I in enumerate(P.I):
            for x in I:
                t=inv[x[0]]
                if t[3]>=2:mx[(j,t[2])]=max(mx.get((j,t[2]),0),t[3])
        z=sum(math.log2(v) for v in mx.values() if v>=64);pw=max(pw,z/g);npw+=len(mx)
    print('cover intervals',cnt,'max total list/g',round(worst,2),'max sum log e(>=64)/g',round(pw,2),'run bases',npw)
