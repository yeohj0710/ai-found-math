"""Separate checks written from the definitions. Imports nothing from checks-1. argv: partition, periods or cover"""
import sys,random,math,time,itertools
part=sys.argv[1];t0=time.time();rnd=random.Random(5);LIM=45
S=[1.5**j for j in range(60)];U=[int(x) for x in S];R=[0]
for j in range(59):R.append(R[-1]+3*U[j])
class Part:
    """nested partitions of several words with shared label tables and random orders"""
    def __init__(s,seed): s.ids={};s.rank={};s.r=random.Random(seed)
    def lab(s,key):
        if key not in s.ids: s.ids[key]=len(s.ids);s.rank[s.ids[key]]=s.r.random()
        return s.ids[key]
    def run(s,w,levels):
        bl=[(i,i+1,s.lab(('c',ch))) for i,ch in enumerate(w)];P=[bl];I=[];runs=[]
        for j in range(levels):
            out=[];i=0
            while i<len(bl):
                k=i+1
                if bl[i][1]-bl[i][0]<=U[j]:
                    while k<len(bl) and bl[k][2]==bl[i][2]:k+=1
                if k-i>1: runs.append((j,bl[i][0],bl[i][1]-bl[i][0],k-i,bl[i][2]))
                out.append((bl[i][0],bl[k-1][1],s.lab(('r',j,bl[i][2],k-i))));i=k
            I.append(out);act=[b[1]-b[0]<=U[j] for b in out];n=len(out)
            for x in range(n-1): assert not(act[x] and act[x+1] and out[x][2]==out[x+1][2])
            g=[];cur=[]
            for x in range(n):
                cut=(x==0) or not act[x] or not act[x-1] or (x+1<n and act[x+1] and s.rank[out[x-1][2]]>s.rank[out[x][2]]<s.rank[out[x+1][2]])
                if cut and cur:g.append(cur);cur=[]
                cur.append(out[x])
            g.append(cur);bl=[(c[0][0],c[-1][1],s.lab(('g',j)+tuple(z[2] for z in c))) for c in g];P.append(bl)
        return P,I,runs
def rword(n):
    """repetitive words with nested powers"""
    k=rnd.randrange(1,4);ws=[[c] for c in range(k)]
    while len(ws[-1])<n:
        a=rnd.choice(ws[-4:]);b=rnd.choice(ws);ws.append(a*rnd.randrange(2,60) if rnd.random()<.35 and len(a)<200 else a+b)
        if len(ws)>60:break
    return ws[-1][:n]
if part=='partition':
    st=dict(words=0,density=0.,local=0,runs=0,short=0,maxe=0,maxshort=0)
    while time.time()-t0<LIM:
        n=rnd.randrange(200,5000);w=rword(n);n=len(w);lev=1
        if rnd.random()<.4:
            u=rword(rnd.randrange(1,9));w=w[:200]+u*rnd.randrange(1024,1024+3000//len(u)*2)+w[-200:];n=len(w)
        while S[lev]<n and lev<25:lev+=1
        T=Part(rnd.random());P,I,runs=T.run(w,lev);st['words']+=1
        cutsP=[{b[0] for b in p}|{n} for p in P]
        for _ in range(60):
            j=rnd.randrange(lev+1);x=rnd.randrange(1,n+1);a=rnd.randrange(0,n-x+1)
            c=sum(1 for b in P[j] if b[0]<a+x and b[1]>a);assert c<=9*(1+x/S[j]);st['density']=max(st['density'],c/(9*(1+x/S[j])))
        # locality: a fragment placed in another context
        for _ in range(3):
            x=rnd.randrange(20,min(n,1500));a=rnd.randrange(0,n-x+1)
            left=rword(rnd.randrange(1,120));v=left+w[a:a+x]+rword(rnd.randrange(1,120));o=len(left)
            Q,_,_=T.run(v,min(lev,18))
            for j in range(len(Q)):
                c2={b[0] for b in Q[j]}
                for p in range(R[j],x-R[j]+1):
                    assert ((a+p) in cutsP[j])==((o+p) in c2);st['local']+=1
        # section 5
        for (j,a,p,e,lb) in runs:
            if e>=1024:
                X=w[a:a+p];assert S[j]<=18*p and all(X[d:]+X[:d]!=X for d in range(1,p))
                l=a;r=a+p*e
                while l and w[l-1]==w[l-1+p]:l-=1
                while r<n and w[r]==w[r-p]:r+=1
                D=r-l;assert D/p-218<=e<=D/p;st['runs']+=1;st['maxe']=max(st['maxe'],D/p-e)
        # section 8: powers of short words are cheap
        for _ in range(2):
            u=rword(rnd.randrange(1,12));m=rnd.randrange(2,2500//len(u)+3)
            v=rword(100)+u*m+rword(100);Q,_,_=T.run(v,18);o=len(rword(1))*0+100
            for i in range(18):
                if S[i]>16*len(u):
                    # locate power robustly
                    st['short']+=1
                    base=len(v)-100-len(u)*m if len(v)>=len(u)*m+100 else 0
                    c=sum(1 for b in Q[i] if b[0]<base+len(u)*m and b[1]>base);st['maxshort']=max(st['maxshort'],c)
                    if len(v)==len(u)*m+200: assert c<82
    print(part,st)
if part=='periods':
    # lemma 5 with the paper's constants on random grammars, lengths kept implicit by runs of up to 60000 letters
    st=dict(graphs=0,intervals=0,binary=0,two=0,maxratio=0.,cls=0)
    def prim(x):
        n=len(x);return next(d for d in range(1,n+1) if n%d==0 and x[:d]*(n//d)==x)
    def canon(x): return min(x[i:]+x[:i] for i in range(len(x)))
    while time.time()-t0<LIM:
        V=['a','b'];rule=[None,None]
        for _ in range(rnd.randrange(4,26)):
            if rnd.random()<.45:
                A=rnd.choice(V[-6:]);k=rnd.choice([2,3,4,5,17,300,1100,1500]) 
                if len(A)*k>60000: continue
                for kk in (2,3):
                    if kk<k and A*kk not in V: V.append(A*kk);rule.append(('b',len(A)))
                V.append(A*k);rule.append(('p',len(A)) if k>3 else ('b',len(A)))
            else:
                A,B=rnd.choice(V[-7:]),rnd.choice(V[-7:])
                if len(A+B)>60000: continue
                V.append(A+B);rule.append(('b',len(A)))
        # final word contains everything, with flanks
        w='('+V[-1]+')';V+=['(',')','('+V[-1],w];rule+=[None,None,('b',1),('b',len(w)-1)]
        n=len(w);st['graphs']+=1;tg={}
        # maximal intervals with period p<=n/1024, D>=1024p
        for p in range(1,n//1024+1):
            i=0
            while i+p<n:
                if w[i]!=w[i+p]: i+=1;continue
                k=i
                while k+p<n and w[k]==w[k+p]:k+=1
                D=k-i+p
                if D>=1024*p and prim(w[i:i+p])==p: tg.setdefault((canon(w[i:i+p]),p),{})[D]=w[i-1:i+D+1]
                i=k+1
        two={};cnt=0
        for (C,p),ds in tg.items():
            st['cls']+=1
            cnt+=len({x for D in ds for x in range(max(1024,math.ceil(D/p-218)),D//p+1)})
            for D,fw in ds.items():
                st['intervals']+=1
                v=next(i for i,x in enumerate(V) if fw in x);assert rule[v][0]=='b';st['binary']+=1
                cut=rule[v][1];at=V[v].find(fw)
                while at>=0:
                    x=cut-at-1;y=D-x
                    assert 0<=x<=D
                    if x>=3*p and y>=3*p: two.setdefault(v,set()).add((C,D,x))
                    at=V[v].find(fw,at+1)
        for v,q in two.items(): assert len(q)==1;st['two']+=1
        st['maxratio']=max(st['maxratio'],cnt/len(V))
    print(part,st)
if part=='cover':
    st=dict(n=0,worst=0.)
    while time.time()-t0<LIM/2:
        n=rnd.randrange(3,16);par=[None if i==0 or rnd.random()<.15 else rnd.randrange(max(0,i-3),i) for i in range(n)]
        N=rnd.randrange(2,11);d=rnd.randrange(1,5);G=[set(rnd.sample(range(n),min(n,rnd.randrange(1,d+1)))) for _ in range(N)]
        def arm():
            v=rnd.randrange(n);p=[v]
            while par[p[-1]] is not None and rnd.random()<.7:p.append(par[p[-1]])
            return p[::-1]
        cov=set().union(*G);Q=[]
        for _ in range(rnd.randrange(1,12)):
            a=[arm() for _ in range(rnd.randrange(1,3))]
            if cov&set(sum(a,[])):Q.append(a)
        if not Q:continue
        hit=lambda sel,a:any(G[g]&set(sum(a,[])) for g in sel)
        opt=next(k for k in range(1,N+1) for s in itertools.combinations(range(N),k) if all(hit(s,a) for a in Q))
        q=1
        while True:
            wt=[1.]*N;T=0;ok=False;lim=8*q*(1+math.ceil(math.log2(N)))
            while T<=lim:
                W=sum(wt);bad=next((a for a in Q if sum(wt[g] for g in range(N) if hit([g],a))<W/(2*q)),None)
                if bad is None:ok=True;break
                for g in range(N):
                    if hit([g],bad):wt[g]*=2
                T+=1
            if ok:break
            q*=2
        assert q<2*opt or q<=2*opt
        X=2*q;W=sum(wt);wt=[x*X/W for x in wt];mu=lambda s:sum(wt[g] for g in range(N) if G[g]&s)
        ww=[mu({v}) for v in range(n)];seg={}
        for v in range(n):
            s=[v]
            while mu(set(s))<.25 and par[s[-1]] is not None:s.append(par[s[-1]])
            if mu(set(s))>=.25:seg[v]=set(s)
        sel=[];rem=dict(seg)
        while sum(ww[v] for v in rem)>X:
            g=max(range(N),key=lambda g:sum(ww[v] for v in rem if rem[v]&G[g]))
            tot=sum(ww[v] for v in rem);sel.append(g);rem={v:s for v,s in rem.items() if not s&G[g]}
            assert sum(ww[v] for v in rem)<=tot*(1-1/(4*X))+1e-9
        pos={}
        def P(v):
            if v is None:return 0
            if v not in pos:pos[v]=P(par[v])+(ww[par[v]] if par[v] is not None and par[v] in rem else 0) if par[v] is not None else 0
            return pos[v]
        best=None
        for sh in {P(v)%.25 for v in rem}|{(P(v)+ww[v])%.25 for v in rem}|{0.}:
            for eps in (0,1e-9):
                o=sh+eps;vs=[v for v in rem if math.floor((P(v)+ww[v]-o-1e-12)/.25)>=math.ceil((P(v)-o-1e-12)/.25)]
                if best is None or len(vs)<len(best):best=vs
        assert len(best)<=4*X
        sel+= [next(g for g in range(N) if v in G[g]) for v in best]
        assert all(hit(sel,a) for a in Q),'uncovered'
        st['n']+=1;st['worst']=max(st['worst'],len(set(sel))/(opt*math.log(2+d)))
    print(part,st)
print(round(time.time()-t0,1),'s')
