import numpy as np, random, itertools, math
from fractions import Fraction as Fr
# 1. MGG gap
def mgg(n):
    L=np.zeros((n*n,n*n)); E=[]
    for x in range(n):
        for y in range(n):
            u=x*n+y
            for a,b in ((x+2*y,y),(x+2*y+1,y),(x,y+2*x),(x,y+2*x+1)):
                v=(a%n)*n+b%n; E.append((u,v))
                if u!=v: L[u,u]+=1;L[v,v]+=1;L[u,v]-=1;L[v,u]-=1
    return L,E
print("gaps",{n:round(float(np.linalg.eigvalsh(mgg(n)[0])[1]),4) for n in (2,4,8,16,32)}, 8-5*2**.5)
# 2. one replacement step; exact construction, colour conditions checked
def step(s,edges,b,col,rng):
    nb=[[] for _ in range(s)]
    for i,(u,v) in enumerate(edges): nb[u].append((v,i)); nb[v].append((u,i))
    for u in range(s):
        d=len(nb[u])
        if d:
            c=[0]*b
            for v,_ in nb[u]: c[col[v]]+=1
            if min(c)<d/(2*b) or max(c)>2*d/b: return None
            if d/b+2>2*d/b: return None
    # edge colouring by Euler halving
    ec=[0]*len(edges)
    def halve(ids):
        adj={}
        E=[]
        for i in ids: E.append((('o',edges[i][0]),('i',edges[i][1]),i))
        deg={}
        for a,c,_ in E: deg[a]=deg.get(a,0)+1;deg[c]=deg.get(c,0)+1
        for a in list(deg):
            if deg[a]%2:
                x=('i','*') if a[0]=='o' else ('o','*')
                E.append((a,x,-1) if a[0]=='o' else (x,a,-1)); deg[x]=deg.get(x,0)+1
        if deg.get(('i','*'),0)%2:
            assert deg[('o','*')]%2; E.append((('o','*'),('i','*'),-1))
        for k,(a,c,_) in enumerate(E): adj.setdefault(a,[]).append((c,k)); adj.setdefault(c,[]).append((a,k))
        used=[0]*len(E); A=[];B=[]
        for st in adj:
            cur=st; par=0
            # alternate: left->right =A, right->left =B on closed Euler tours
            stack=[st]
            while True:
                while adj[cur] and used[adj[cur][-1][1]]: adj[cur].pop()
                if not adj[cur]: break
                nx,k=adj[cur].pop(); used[k]=1
                (A if cur[0]=='o' else B).append(E[k][2]); cur=nx
        return [i for i in A if i>=0],[i for i in B if i>=0]
    groups=[list(range(len(edges)))]
    while len(groups)<b: groups=[g for G in groups for g in halve(G)]
    for c,g in enumerate(groups):
        for i in g: ec[i]=c
    L=np.zeros((s,s)); cnt=0
    def add(p,q):
        nonlocal cnt
        cnt+=1
        if p!=q: L[p,p]+=1;L[q,q]+=1;L[p,q]-=1;L[q,p]-=1
    _,Gb=mgg(int(b**.5)); a={}
    for u in range(s):
        if not nb[u]: continue
        rows=[[v for v,_ in nb[u] if col[v]==c] for c in range(b)]
        t=1
        while t<max(map(len,rows)): t*=4
        for r in rows: rng.shuffle(r)
        T=[[r[i%len(r)] for i in range(t)] for r in rows]
        _,Gt=mgg(int(round(t**.5)))
        for c in range(b):
            for i,j in Gt: add(T[c][i],T[c][j])
        for i in range(t):
            for c,e in Gb: add(T[c][i],T[e][i])
        ptr=[0]*b; use={}
        for v,i in nb[u]:
            c=ec[i]; a[u,i]=rows[c][ptr[c]%len(rows[c])]; ptr[c]+=1
            use[a[u,i]]=use.get(a[u,i],0)+1
        assert max(use.values())<=4, use
        assert max(ptr)<=len(nb[u])/b+2
    for i,(u,v) in enumerate(edges):
        assert col[a[u,i]]==col[a[v,i]]; add(a[u,i],a[v,i])
    assert cnt<=129*len(edges)
    LG=np.zeros((s,s))
    for u,v in edges: LG[u,u]+=1;LG[v,v]+=1;LG[u,v]-=1;LG[v,u]-=1
    w,V=np.linalg.eigh(LG); k=w>1e-8; N=V[:,~k]
    ker=np.abs(L@N).max()
    X=V[:,k]/np.sqrt(w[k]); r=np.linalg.eigvalsh(X.T@L@X)
    return r[0],r[-1],ker,cnt/len(edges)
rng=random.Random(5); res=[]
for tr in range(400):
    s=rng.choice([32,40,64]); kind=rng.choice(['c','b','r','two'])
    b=4; col=[i%b for i in range(s)]; rng.shuffle(col)
    if kind=='c': E=[(i,j) for i in range(s) for j in range(i)]
    elif kind=='b':
        side=[0]*s
        for c in range(b):
            m=[i for i in range(s) if col[i]==c]
            for i in m[::2]: side[i]=1
        E=[(i,j) for i in range(s) for j in range(i) if side[i]!=side[j]]
    elif kind=='two':
        side=[0]*s
        for c in range(b):
            m=[i for i in range(s) if col[i]==c]
            for i in m[::2]: side[i]=1
        E=[(i,j) for i in range(s) for j in range(i) if side[i]==side[j]]
        A=[i for i in range(s) if side[i]];Bq=[i for i in range(s) if not side[i]]; E.append((A[0],Bq[0]))
    else: E=[(i,j) for i in range(s) for j in range(i) if rng.random()<.7]
    E=[e if rng.random()<.5 else e[::-1] for e in E]
    o=step(s,E,b,col,rng)
    if o: res.append((kind,)+o)
    if len(res)>=60: break
for k in 'c b r two'.split():
    q=[r for r in res if r[0]==k]
    if q: print(k,len(q),"min %.3f max %.2f ker %.1e copies/e %.1f"%(min(r[1] for r in q),max(r[2] for r in q),max(r[3] for r in q),max(r[4] for r in q)))
print("allowed: min 1/60=%.4f max 1087"%(1/60))
