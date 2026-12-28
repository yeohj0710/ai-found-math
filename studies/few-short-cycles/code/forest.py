# simulator of the rules of Appendix B, written from the statement. Deaths are chosen by a random adversary, not by Dijkstra. All frames are full (P = 0).
import random,sys,time
def host(rnd,n):
    A=[set() for _ in range(n)]; m=rnd.random()
    def add(u,v):
        if u!=v and v not in A[u] and len(A[u])<3 and len(A[v])<3: A[u].add(v);A[v].add(u)
    if m<.35:
        for v in range(1,n): add(v,v-1)
        for _ in range(rnd.choice([0,n//8,n//2,n])): add(rnd.randrange(n),rnd.randrange(n))
    elif m<.6:
        for v in range(1,n): add(v,rnd.randrange(max(0,v-6),v))
        for _ in range(rnd.choice([0,n//4,n])): add(rnd.randrange(n),rnd.randrange(n))
    else:
        for _ in range(4*n): add(rnd.randrange(n),rnd.randrange(n))
    return A
class Sim:
    def __init__(s,seed):
        r=s.r=random.Random(seed); s.n=n=r.choice([12,30,60,120]); s.A=host(r,n); s.E=sum(map(len,s.A))//2
        s.g=r.choice([2,2,3,4]); s.b=r.choice([1,1,2,3]); s.k=r.choice([2,2,3,5]); s.h=r.choice([2,4,7,10])
        s.live=set(range(n)); s.f={}; s.nb=[{} for _ in range(n)]   # nb[v][u]='I' or 'B'
        s.ob=[None]*n; s.birth={}; s.nid=0; s.adm=[None]*n; s.bm={}
        s.tick={}; s.tid=0; s.gap=[0]*n
        s.c=dict(expS=0,expD=0,idle=0,short=0,cuts=0,Z=0,L=0,split=0,made=0,act=0,cold=0,loose=0,pint=0,brev=0,tick=0,peel=0,changed=0,frames=0,adm=0,promo=0)
        s.pd=r.choice([0,.1,.4]); s.pc=r.choice([.6,.8,.95]); s.pj=r.choice([.7,.9,.98]); s.pa=r.choice([.1,.5,1]); s.pw=r.choice([.05,.3]); s.near=r.random()<.5; s.big=r.random()<.5; s.first=r.choice([(1,1,2,5),(1,1,2,5),(20,40)])
    def e(s,u,v,t): s.nb[u][v]=t; s.nb[v][u]=t
    def cut(s,u,v): del s.nb[u][v]; del s.nb[v][u]
    def comp(s,v,t=None):
        S={v};st=[v]
        while st:
            x=st.pop()
            for y,z in s.nb[x].items():
                if y not in S and (t is None or z==t): S.add(y);st.append(y)
        return S
    def blocks(s,T):
        out=[];T=set(T)
        while T: B=s.comp(next(iter(T)),'I'); out.append(B); T-=B
        return out
    def new(s,B,d):
        s.nid+=1; s.birth[s.nid]=d
        for v in B: s.ob[v]=s.nid
        s.bm[s.nid]=set(B); return s.nid
    def end(s,B):
        for v in B: s.ob[v]=None
    def untick(s,T):
        for v in T:
            if v in s.tick:
                i=s.tick[v][1]
                for w in [w for w,q in s.tick.items() if q[1]==i]: del s.tick[w]
    def die(s,v):
        s.untick(s.comp(v)); s.end(s.comp(v,'I'))
        for u in list(s.nb[v]): s.cut(u,v)
        s.live.discard(v)
    def branch(s,T,x,y):     # side of y after removing xy
        S={y};st=[y]
        while st:
            a=st.pop()
            for z in s.nb[a]:
                if z in T and z not in S and not(a==y and z==x): S.add(z);st.append(z)
        return S
    def frame(s,d):
        r=s.r;c=s.c;c['frames']+=1
        ent={(u,v):t for u in s.live for v,t in s.nb[u].items() if u<v}; eob={v:s.ob[v] for v in s.live}; nid0=s.nid
        prom=set(); avail=set(); work=[]; seltrees=[]; peeled=[]; exp=[]; touched=set(); cuts0=set()
        def select(v):
            T=s.comp(v); s.untick(T); seltrees.append(set(T)); touched.update(T)
            br=[(u,w) for u in T for w,t in s.nb[u].items() if u<w and t=='B']
            c['peel']+=bool(br)
            for u,w in br: s.cut(u,w)
            avail.update(T); return T
        def activate(w):     # returns the new working unit with witness w
            B=s.comp(w,'I'); o=s.ob[w]; prom.add(w)
            if o is not None and d<s.birth[o]+s.b: c['act']+=1; avail.difference_update(B); return set(B)
            if o is not None: c['act']+=1; exp.append((o,set(B),s.birth[o],{v:s.adm[v] for v in s.bm[o]})); s.end(B)
            elif len(B)>1: c['cold']+=1
            if len(B)>1:
                peeled.append(set(B))
                for u in B:
                    for x in list(s.nb[u]): s.cut(u,x)
            avail.discard(w); c['loose']+=1; return {w}
        for _ in range(r.choice(s.first)):
            x=r.choice(tuple(s.live))
            if x in touched: continue
            T=select(x); bl=s.blocks(T)
            for i,B in enumerate(r.sample(bl,len(bl))):
                if i==0 or r.random()<s.pa:
                    w=r.choice(tuple(B)); cold=s.ob[w] is None or d>=s.birth[s.ob[w]]+s.b
                    work.append(activate(w))
                    if cold:
                        for v in B-{w}:
                            if r.random()<s.pw: work.append(activate(v))
        cnt=lambda T: len(s.blocks(T)) if any(s.ob[v] is not None for v in T) else 0
        stall=0
        while stall<6 and work and r.random()<.995:
            i=r.randrange(len(work)); T=work[i]
            if cnt(T)>=s.k or r.random()>s.pj: stall+=1; continue
            ex=[(x,y) for x in T for y in s.A[x] if y in s.live and y not in T]
            if not ex: stall+=1; continue
            if s.big:
                W={v:len(U) for U in work for v in U}; m=max(W.get(y,0) for _,y in ex); ex=[p for p in ex if W.get(p[1],0)==m]
            x,y=r.choice(ex); j=next((j for j,U in enumerate(work) if y in U),None)
            if j is None:
                if y not in touched: select(y)
                assert y in avail; U=activate(y)
            else: U=work[j]
            prom.update((x,y)); work=[Q for q,Q in enumerate(work) if q!=i and q!=j]
            assert y not in s.nb[x]
            lt=s.ob[x] is None; lu=s.ob[y] is None; N=T|U
            if lt and lu:
                s.e(x,y,'I')
                if len(N)>=s.g:
                    for v in N: s.adm[v]=d
                    c['made']+=1; c['adm']+=len(N); s.new(N,d)
            elif lt or lu:
                s.e(x,y,'I'); o=s.ob[y] if lt else s.ob[x]
                for v in (T if lt else U): s.ob[v]=o; s.adm[v]=d; prom.add(v); c['adm']+=1
            else: s.e(x,y,'B')
            B=s.comp(x,'I')
            if s.ob[x] is not None and len(B)>4*s.g:
                assert len(B)<=5*s.g-1
                best=min(((abs(2*len(s.branch(B,p,q0))-len(B)),p,q0) for p in B for q0,t in s.nb[p].items() if t=='I'))
                Y=s.branch(B,best[1],best[2]); s.e(best[1],best[2],'B'); c['promo']+=1; c['split']+=1
                assert s.g<=len(Y)<=4*s.g and s.g<=len(B)-len(Y)<=4*s.g
                s.new(Y,d); s.new(B-Y,d)
            z=cnt(N)
            if z>6*s.k:
                def w(S): return len({min(Q) for Q in s.blocks(N)}&S)
                best=min(((abs(2*w(s.branch(N,p,q0))-z),p,q0) for p in N for q0 in s.nb[p]))
                p,q0=best[1:]; Y=s.branch(N,p,q0)
                if s.nb[p][q0]=='I':
                    B=s.comp(p,'I'); c['promo']+=1; c['split']+=1; s.new(B&Y,d); s.new(B-Y,d)
                s.cut(p,q0); c['cuts']+=1; a1=cnt(Y);a2=cnt(N-Y); assert s.k<=a1<=6*s.k and s.k<=a2<=6*s.k,(z,a1,a2,s.k)
                work+=[Y,N-Y]
            else: work.append(N)
            stall=0
        for T in work:
            z=cnt(T); c['Z' if z>=s.k else 'L']+=1
            for B in s.blocks(T):
                o=s.ob[next(iter(B))]
                if o is not None and len(B)>=s.g>len(s.bm[o]): s.bm[o]=set(B)
                if s.ob[next(iter(B))] is not None and len(B)<s.g: c['short']+=1; s.end(B)
        rest=set(touched)
        mine=[]
        while rest:
            T=s.comp(next(iter(rest))); rest-=T; s.tid+=1; mine.append((s.tid,T))
            for v in T: s.tick[v]=(d,s.tid)
        # children and deaths
        while s.live:
            x=r.random()
            if x<s.pd and s.live:
                v=r.choice(tuple(prom&s.live) or tuple(s.live)) if s.near else r.choice(tuple(s.live)); s.die(v)
            elif d<s.h and r.random()<s.pc: prom|=s.frame(d+1)
            else: break
        for v in prom&s.live: s.die(v)
        # restoration
        for (o,B,a,ad) in exp:
            if B&s.live: c['expS']+=1
            else:
                c['expD']+=1; assert len(ad)>=s.g and all(d-x>=s.b for x in ad.values())
                for v,x in ad.items(): s.gap[v]+=d-x
        for u in s.live:
            for v in s.nb[u]:
                if u<v: assert (u,v) in ent,'fresh link survives'
        for v in list(s.live):
            o=s.ob[v]
            if o is not None and o>nid0:
                B=s.comp(v,'I'); assert len(B)>=s.g; c['idle']+=1; s.end(B)
        res=set()
        for (u,v),t in ent.items():
            if u in s.live and v in s.live:
                if v not in s.nb[u]: res.add((u,v))
                s.e(u,v,t)
        for v in s.live: assert s.ob[v] is None or s.ob[v]==eob[v]
        for o in {s.ob[v] for v in s.live}-{None}: assert {v for v in s.live if s.ob[v]==o}=={v for v in eob if eob[v]==o}
        seen=set()
        for u,v in res:
            if u not in seen: T=s.comp(u); seen|=T; c['changed']+=1; s.untick(T)
        for B in peeled:
            S=B&s.live
            while S: S-=s.comp(next(iter(S)),'I'); c['pint']+=1
        for T in seltrees:
            S=T&s.live
            while S:
                U=s.comp(next(iter(S))); S-=U; c['brev']+=any(t=='B' for x in U for t in s.nb[x].values())
        for i,T in mine:
            if T<=s.live and all(s.tick.get(v)==(d,i) for v in T): c['tick']+=1
            for v in T:
                if s.tick.get(v)==(d,i): del s.tick[v]
        return prom
    def run(s):
        while s.live: s.frame(0)
        c=s.c;N=s.n;E=s.E;X=N*(s.h+1)/(s.g*s.b); D=N+c['expS']+c['expD']+c['short']+c['idle']
        births=c['made']+2*c['split']
        q=dict(expS=(c['expS'],E),expD=(c['expD'],X),gap=(max(s.gap),s.h),idle=(c['idle'],4*E),short=(c['short'],2*c['cuts']),cutsZ=(c['cuts'],c['Z']),births=(c['made']+c['split'],D),act=(c['act'],(s.b+1)*births),kZ=(s.k*c['Z'],c['act']+births),
               pint=(c['pint'],E),brev=(c['brev'],E+c['promo']),tick=(c['tick'],E),adm=(c['adm'],4*s.g*D),changed=(c['changed'],E+c['cuts']+E+c['promo']),peel=(c['peel'],c['Z']+c['L']+3*N+c['changed']))
        for a,(x,y) in q.items(): assert x<=y,(a,x,y,s.n,s.g,s.b,s.k,s.h)
        return q,c
if __name__=='__main__':
    t0=time.time();sd=int(sys.argv[1])*10**6;mx={};tot={};k=0;err={}
    while time.time()-t0<float(sys.argv[2]):
        sd+=1
        try: q,c=Sim(sd).run()
        except AssertionError as e: err.setdefault(str(e)[:60],[]).append(sd); continue
        k+=1
        for a,(x,y) in q.items(): mx[a]=max(mx.get(a,0),x/y if y else 0)
        for a in c: tot[a]=tot.get(a,0)+c[a]
    print('graphs',k,'errors',{a:(len(b),b[:3]) for a,b in err.items()}); print('largest quotient',{a:round(b,2) for a,b in mx.items()}); print(tot)
