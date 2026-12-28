"""Direct simulation of the frame rules of the paper with forced small parameters. Checks exactness, not running time."""
import heapq, random, sys
INF=(float('inf'),0,0)
def ext(k,w,y): return INF if k==INF else (k[0]+w,k[1]+1,y)
class Block:
    __slots__=('m','ret','born','ended','lst','cur')
    def __init__(s,m,ret=False,born=0): s.m=set(m); s.ret=ret; s.born=born; s.ended=False; s.lst=None; s.cur=0
class Frame:
    def __init__(s,level,cap,depth): s.level=level; s.cap=cap; s.depth=depth; s.recs={}; s.prom=set(); s.tick=[]; s.snap=[]; s.deaths=0; s.entry={}; s.sel=set(); s.post={}; s.fresh=set(); s.entryblk={}; s.J=s.S=s.Z=s.L=s.act=0; s.exp=[]; s.cold=[]; s.lp=set()
class Sim:
    def __init__(s,n,arcs,marked,src,g=2,k=2,b=1,F=2,I0=1,S0=2,lim=6,rnd=None):
        s.w=arcs; s.g=g; s.k=k; s.b=b; s.F=F; s.I0=I0; s.S0=S0; s.lim=lim; s.rnd=rnd or random.Random(0)
        s.nb={v:set() for v in range(n)}
        for (u,v) in arcs: s.nb[u].add(v); s.nb[v].add(u)
        import collections
        s.c=collections.Counter(); s.host={v:set(q) for v,q in s.nb.items()}
        s.marked=marked; s.live=set(range(n)); s.f={}; s.blk={v:Block([v]) for v in range(n)}
        s.raw={v:INF for v in range(n)}; s.a={v:INF for v in range(n)}; s.stack=[]; s.silent={}; s.where={}
        s.src=src; s.d=s.dij(); s.out={}; s.st=dict(partial=0,full=0,sup=0,blocked=0,large=0,split=0,cut=0,expire=0,reinst=0,skip=0,silence=0,list=0,prom=0)
    def dij(s):
        d={s.src:(0,0,s.src)}; h=[(d[s.src],s.src)]; done={}
        while h:
            k,x=heapq.heappop(h)
            if x in done: continue
            done[x]=k
            for y in s.nb[x]:
                if (x,y) in s.w and y not in done:
                    e=ext(k,s.w[x,y],y)
                    if y not in d or e<d[y]: d[y]=e; heapq.heappush(h,(e,y))
        return done
    E=staticmethod(lambda u,v:(u,v) if u<v else (v,u))
    def comp(s,v,types='IB',ban=None):
        c={v}; q=[v]
        while q:
            x=q.pop()
            for y in s.nb[x]:
                if y not in c and s.f.get(s.E(x,y),'-') in types and s.E(x,y)!=ban: c.add(y); q.append(y)
        return c
    def within(s,verts,src,edge_ok):
        """multiple source keys inside verts along forest edges"""
        d=dict(src); h=[(k,x) for x,k in d.items() if k!=INF]; heapq.heapify(h); done={}
        while h:
            k,x=heapq.heappop(h)
            if x in done: continue
            done[x]=k
            for y in s.nb[x]:
                if y in verts and y not in done and (x,y) in s.w and edge_ok(s.E(x,y)):
                    e=ext(k,s.w[x,y],y)
                    if e<d.get(y,INF): d[y]=e; heapq.heappush(h,(e,y))
        return done
    def pv(s,b): 
        r=s.within(b.m,{v:s.raw[v] for v in b.m},lambda e:s.f.get(e)=='I')
        return {v:r.get(v,INF) for v in b.m}
    def p(s,x): return s.pv(s.blk[x])[x]
    def end(s,b):
        if b.ended: return
        q=s.pv(b)
        for v in b.m: s.raw[v]=q[v]
        b.ended=True; b.lst=sorted((q[v],v) for v in b.m); b.cur=0
    # records and tickets
    def touch(s,v):
        c=s.comp(v); r=min(c)
        if r in s.where: del s.where[r].recs[r]; del s.where[r]
        s.silent.pop(r,None)
    def issue(s,v):
        c=s.comp(v); r=min(c); k=min(s.a[x] for x in c)
        assert r not in s.where and r not in s.silent
        if k!=INF:
            for f in reversed(s.stack):
                if k<f.cap: f.recs[r]=k; s.where[r]=f; return
            assert False
    def silence(s,v,f):
        c=s.comp(v); r=min(c); k=min(s.a[x] for x in c); assert r not in s.where and r not in s.silent
        if k!=INF: assert k>=f.cap; s.silent[r]=f; s.st['silence']+=1
    def assign(s,x,val,thr):
        assert val==s.d.get(x), ('wrong',x,val,s.d.get(x))
        heads=[y for y in s.nb[x] if y in s.live and y!=x and (x,y) in s.w]
        upd=[]
        for y in heads:
            e=ext(val,s.w[x,y],y)
            if e<thr: s.st['skip']+=1
            elif e<s.a[y]: upd.append((y,e))
        s.touch(x)
        for y,_ in upd: s.touch(y)
        b=s.blk[x]; s.end(b); pieces=[y for y in s.nb[x] if s.f.get(s.E(x,y))]
        for y in pieces: del s.f[s.E(x,y)]
        s.live.discard(x); s.out[x]=val; s.a[x]=INF
        rest=b.m-{x}
        while rest:
            c=s.comp(next(iter(rest)),'I'); nbk=Block(c)
            for v in c: s.blk[v]=nbk
            rest-=c
        for y in s.nb[x]: s.nb[y].discard(x)
        s.nb[x]=set()
        for y,e in upd: s.a[y]=min(s.a[y],e)
        seen=set()
        for y in pieces+[y for y,_ in upd]:
            r=min(s.comp(y))
            if r not in seen: seen.add(r); s.issue(y)
        for f in s.stack: f.deaths+=1
    # preparation
    def units(s,c):
        bs={id(s.blk[v]) for v in c if s.blk[v].ret}
        return len(bs) if bs else 1
    def exit(s,c):
        dist=s.within(c,{v:s.a[v] for v in c},lambda e:e in s.f); best=(INF,None)
        for x,kx in dist.items():
            for y in s.nb[x]:
                if (x,y) in s.w and s.E(x,y) not in s.f:
                    e=ext(kx,s.w[x,y],y)
                    if e<best[0]: best=(e,(x,y))
        return best
    def prep(s,f,roots):
        g,k=s.g,s.k; B=f.cap; W=set(); selected=f.sel; loose=set()
        def select(v):
            c=s.comp(v); assert not (c&selected); s.touch(v)
            for x in c:
                f.entryblk[x]=s.blk[x]
                for y in s.nb[x]:
                    e=s.E(x,y)
                    if e in s.f: f.entry[e]=s.f[e]
            selected.update(c)
            for e in [e for e in f.entry if e[0] in c and s.f.get(e)=='B']: del s.f[e]
            return c
        def activate(b,y):
            f.prom.add(y); s.st['prom']+=1
            if b.ret: f.act+=1
            if b.ret and f.depth<b.born+s.b: return False
            if b.ret: s.st['expire']+=1; f.exp.append(set(b.m))
            elif len(b.m)>1: f.cold.append(set(b.m))
            mem=set(b.m); s.end(b)
            for x in mem:
                for z in list(s.nb[x]): 
                    if s.E(x,z) in s.f: del s.f[s.E(x,z)]
            for x in mem: s.blk[x]=Block([x]); loose.add(x)
            return True
        verts=[]
        for r in roots: verts+=select(r)
        seen=set()
        for v in verts:
            b=s.blk[v]
            if id(b) in seen: continue
            seen.add(id(b)); m=min(b.m,key=lambda x:s.a[x]); keep=b.m
            if s.a[m]<B:
                if activate(b,m):
                    for x in keep:
                        if s.a[x]<B: W.add(x); f.prom.add(x); f.lp.add(x)
                else: W.update(keep)
        def islarge(c): return s.units(c)>=k
        test=[]; done=set()
        for v in sorted(W):
            r=min(s.comp(v))
            if r not in done: done.add(r); test.append(r)
        while test:
            r=test.pop(s.rnd.randrange(len(test))); c=s.comp(r)
            if r not in W or islarge(c): continue
            e,arc=s.exit(c)
            if not e<B: continue
            x,y=arc
            if s.E(x,y) in s.marked or y in c: continue
            f.prom.update((x,y)); s.st['prom']+=2
            if y not in W:
                if y not in selected: select(y)
                b=s.blk[y]
                if y in loose: W.add(y); f.lp.add(y)
                elif activate(b,y): W.add(y); f.lp.add(y)
                else: W.update(b.m)
            cy=s.comp(y); assert not(islarge(c) and islarge(cy))
            lx,ly=not s.blk[x].ret,not s.blk[y].ret; ed=s.E(x,y); f.fresh.add(ed)
            if lx and ly:
                s.f[ed]='I'; c=c|cy
                if len(c)>=g:
                    # all pieces get materialised, then one new object
                    for v in c: s.end(s.blk[v])
                    nbk=Block(c,True,f.depth); f.J+=1
                    for v in c: s.blk[v]=nbk; loose.discard(v)
            elif lx or ly:
                L,b=(c,s.blk[y]) if lx else (cy,s.blk[x])
                for v in L: s.end(s.blk[v])
                s.f[ed]='I'; b.m|=L
                for v in L: s.blk[v]=b; loose.discard(v)
                c=c|cy
                if len(b.m)>4*g:
                    best=None
                    for q in [q for q in s.f if s.f[q]=='I' and q[0] in b.m]:
                        A=s.comp(q[0],'I',q); z=min(len(A),len(b.m)-len(A))
                        if best is None or z>best[0]: best=(z,q,A)
                    z,q,A=best; assert z>=g; mem=set(b.m); s.end(b); s.f[q]='B'; s.st['split']+=1; f.S+=1
                    for part in (A,mem-A):
                        nbk=Block(part,True,f.depth)
                        for v in part: s.blk[v]=nbk
            else: s.f[ed]='B'; c=c|cy
            if s.units(c)>s.lim*k+1:
                best=None
                for q in [q for q in s.f if q[0] in c]:
                    A=s.comp(q[0],'IB',q); z=min(s.units(A),s.units(c-A))
                    if best is None or z>best[0]: best=(z,q,A)
                z,q,A=best; assert z>=k; s.st['cut']+=1
                if s.f[q]=='I':
                    b=s.blk[q[0]]; mem=set(b.m); s.end(b); f.S+=1
                    for part in (mem&A,mem-A):
                        nbk=Block(part,True,f.depth)
                        for v in part: s.blk[v]=nbk
                del s.f[q]
            else: test.append(min(c))
        # finish; large trees are recognised before short children become cold
        big={v for v in selected if v in W and s.units(s.comp(v))>=k}
        for v in list(selected):
            b=s.blk[v]
            if b.ret and len(b.m)<g and v in W: b.ret=False
        rest=set(selected); issue=[]; sil=[]
        while rest:
            v=next(iter(rest)); c=s.comp(v); rest-=c
            if v in W:
                if v in big: f.Z+=1
                else: f.L+=1
            if v in W and not s.blk[v].ret and len(c)>1 and any(s.blk[x] is not s.blk[v] for x in c) and all(s.f.get(s.E(x,y))!='B' for x in c for y in s.nb[x]):
                for x in c: s.end(s.blk[x])
                nbk=Block(c)
                for x in c: s.blk[x]=nbk
            m=min(s.a[x] for x in c)
            if m<B:
                assert v in W
                if v in big: s.st['large']+=1; issue.append(v); continue
                e,arc=s.exit(c)
                if e<B:
                    x,y=arc; assert s.E(x,y) in s.marked or y in c
                    f.prom.add(x); issue.append(v); s.st['blocked']+=1; continue
                s.st['sup']+=1; act={x:s.a[x] for x in c if s.a[x]<B}; low=[]
                for q in [q for q in s.f if s.f[q]=='B' and q[0] in c]:
                    A=s.comp(q[0],'IB',q)
                    for (u,z,side) in ((q[0],q[1],A),(q[1],q[0],c-A)):
                        if (u,z) in s.w:
                            t=s.within(side,{x:s.a[x] for x in side},lambda e:e in s.f and e!=q).get(u,INF); t=ext(t,s.w[u,z],z)
                            if t<B: low.append((z,t))
                for x,t in list(act.items())+low:
                    s.raw[x]=min(s.raw[x],t); f.tick.append((s.blk[x],x))
                for x in act: s.a[x]=INF
                f.snap.append(set(c)); sil.append(v)
            else: sil.append(v)
        for v in issue: s.issue(v)
        for v in sil: s.silence(v,f)
        f.post={e:t for e,t in s.f.items() if e[0] in selected}
    def tally(s,f,full):
        c=s.c; c['J']+=f.J; c['S']+=f.S; c['h']=max(c['h'],f.depth)
        if not full: c['P']+=1+len(f.sel)+len(f.fresh)+f.J+f.S+f.Z+f.L; return
        c['Z']+=f.Z; c['L']+=f.L; c['act']+=f.act; c['loose']+=len(f.lp); c['cold']+=len(f.cold)
        for m in f.exp: c['exp1' if m&s.live else 'exp0']+=1
        def parts(vs,types):
            vs=set(vs)&s.live; out=[]
            while vs:
                q=[vs.pop()]; p=set(q)
                while q:
                    x=q.pop()
                    for y in s.host[x]:
                        if y in vs and f.entry.get(s.E(x,y),'-') in types: vs.discard(y); p.add(y); q.append(y)
                out.append(p)
            return out
        for m in f.exp+f.cold: c['pieces']+=len(parts(m,'I'))
        lost={v for e in f.entry for v in e if v not in s.live}
        for p in parts(f.sel,'IB'):
            if any(f.entry.get(s.E(x,y))=='B' for x in p for y in s.host[x] if y in p): c['bridge']+=1; assert any(y in lost and s.E(x,y) in f.entry for x in p for y in s.host[x]),'tree lost nothing'
    def restore(s,f,full):
        s.tally(f,full)
        S={v for v in f.sel if v in s.live}
        cur={e:t for e,t in s.f.items() if e[0] in S or e[1] in S}
        want={e:t for e,t in f.post.items() if e[0] in s.live and e[1] in s.live}
        assert cur==want, 'child restoration'
        tgt={e:t for e,t in f.entry.items() if e[0] in s.live and e[1] in s.live}
        if full:
            for e in f.fresh: assert e[0] not in s.live and e[1] not in s.live, 'fresh edge survives'
        ch={e for e in set(cur)|set(tgt) if (e in cur)!=(e in tgt)}
        tch=set()
        base=S if not full else {v for e in ch for v in e}
        seen=set()
        for v in base:
            r=min(s.comp(v))
            if r not in seen: seen.add(r); s.touch(v)
        # blocks: retained entry objects untouched stay
        for v in S:
            b=s.blk[v]
            if not (b is f.entryblk[v] and not b.ended): s.end(b)
        for e in cur: del s.f[e]
        s.f.update(tgt)
        rest={v for v in S if s.blk[v].ended}
        while rest:
            c=s.comp(next(iter(rest)),'I'); assert c<=rest or not (c-rest), 'co-opted block'
            nbk=Block(c)
            for x in c: s.blk[x]=nbk
            rest-=c
        seen=set()
        for v in base:
            r=min(s.comp(v))
            if r not in seen: seen.add(r); s.issue(v)
        if full: s.c['tick']+=sum(1 for o in s.silent.values() if o is f)
        for r in [r for r,o in s.silent.items() if o is f]: del s.silent[r]; s.issue(r)
    def close(s,f,C,full):
        assert all(s.a[v]>=C for v in s.live), 'cutoff'
        if full:
            s.st['full']+=1; assert C==f.cap and not f.recs
            for x in sorted(f.prom):
                if x in s.live: q=s.p(x); assert q<C; s.st['late']=s.st.get('late',0)+1; s.assign(x,q,C)
            for b,rep in f.tick:
                if rep in s.live: q=s.p(rep); assert q<C; s.assign(rep,q,C)
                assert b.ended
                while b.cur<len(b.lst) and b.lst[b.cur][0]<C:
                    v=b.lst[b.cur][1]; b.cur+=1
                    if v in s.live: s.st['list']+=1; s.assign(v,s.p(v),C)
        else:
            s.st['partial']+=1; U=[v for c in f.snap for v in c]
            for v in U:
                if v in s.live:
                    q=s.p(v)
                    if q<C: s.assign(v,q,C)
            for v in U:
                if v in s.live:
                    q=s.p(v)
                    if q<s.a[v]: s.touch(v); s.a[v]=q; s.issue(v); s.st['reinst']+=1
        assert all(s.a[v]>=C for v in s.live), 'cutoff after'
        s.restore(f,full)
    def call(s,level,cap,roots,keys):
        f=Frame(level,cap,len(s.stack)); s.stack.append(f)
        if level==0:
            for r,k in zip(roots,keys): f.recs[r]=k; s.where[r]=f
        else: s.prep(f,roots)
        C=cap; full=True; lim=s.S0*s.F**level
        while f.recs:
            if level==0:
                r=min(f.recs,key=lambda r:f.recs[r]); A=f.recs[r]; x=A[2]; assert s.a[x]==A and A==min(s.a[v] for v in s.live)
                s.assign(x,min(A,s.p(x)),A); C1=A
            else:
                o=sorted((k,r) for r,k in f.recs.items()); m=s.rnd.randint(1,min(len(o),s.I0*s.F**(level-1)))
                c1=o[m][0] if m<len(o) else cap
                for k,r in o[:m]: del f.recs[r]; del s.where[r]
                C1=s.call(level-1,c1,[r for _,r in o[:m]],[k for k,_ in o[:m]])
            if f.deaths>=lim and len(s.stack)>1: C=C1; full=False; break
        if full: C=cap
        s.close(f,C,full)
        s.stack.pop()
        if s.stack:
            par=s.stack[-1]
            if not full: par.prom|={x for x in f.prom if x in s.live}
            for r,k in f.recs.items(): assert k<par.cap; par.recs[r]=k; s.where[r]=par
        else: assert full
        return C
    def run(s):
        s.a[s.src]=(0,0,s.src); r=1
        while s.S0*s.F**r<=len(s.live): r+=1
        for v in list(s.live): pass
        s.call(r,INF,[s.src],[s.a[s.src]])
        assert s.out==s.d,'result'
        return s.st
def gen(rnd,n,extra,maxw,oneway):
    """connected-ish random graph with maximum undirected degree three"""
    deg=[0]*n; E=set()
    for v in range(1,n):
        for _ in range(20):
            u=rnd.randrange(max(0,v-rnd.choice((2,6,n))),v)
            if deg[u]<3: E.add((u,v)); deg[u]+=1; deg[v]+=1; break
    for _ in range(extra):
        u,v=rnd.sample(range(n),2)
        if deg[u]<3 and deg[v]<3 and (min(u,v),max(u,v)) not in E: E.add((min(u,v),max(u,v))); deg[u]+=1; deg[v]+=1
    w={}
    for u,v in E:
        x=rnd.random()
        if x>oneway: w[u,v]=rnd.randrange(maxw+1); w[v,u]=rnd.randrange(maxw+1)
        elif rnd.random()<.8: w[u,v]=rnd.randrange(maxw+1)
        else: w[v,u]=rnd.randrange(maxw+1)
    return w,E
def ineq(c,N,E,g,k,b):
    D=c['J']+c['S']; h=max(1,c['h']); P=c['P']
    return {'expired, some alive <= E':(c['exp1'],E),'expired, all dead <= Nh/(gb)':(c['exp0'],N*h/(g*b)),'D <= 9N+P+Nh/(gb)+2Z':(D,9*N+P+N*h/(g*b)+2*c['Z']),
     'retained activations <= 2(b+1)(D+N)':(c['act'],2*(b+1)*(D+N)),'kZ <= (2b+4)(D+N)':(k*c['Z'],(2*b+4)*(D+N)),'internal pieces <= 2E':(c['pieces'],2*E),
     'bridge events <= E+S':(c['bridge'],E+c['S']),'tickets <= E':(c['tick'],E),'loose <= 4g(D+N)+gL':(c['loose'],4*g*(D+N)+g*c['L'])}
if __name__=='__main__':
    import time
    seed=int(sys.argv[1]); T=float(sys.argv[2]); t0=time.time(); best={}; cnt=0; size=0; bad=0; tot={}
    while time.time()-t0<T:
        rnd=random.Random(seed); n=rnd.randint(2,rnd.choice((8,20,60,150,400,900))); w,E=gen(rnd,n,rnd.randint(0,n//2),rnd.choice((0,1,3,20,1000)),rnd.choice((0,.3,.8)))
        marked={e for e in E if rnd.random()<rnd.choice((0,0,.1,.3))}
        g,k,b=rnd.choice((2,3,4)),rnd.choice((2,3,5)),rnd.choice((1,2,3))
        S=Sim(n,w,marked,rnd.randrange(n),rnd=rnd,g=g,k=k,b=b,F=rnd.choice((2,3,4)),I0=rnd.choice((1,2,4,16,100)),S0=rnd.choice((1,2,4,8)),lim=rnd.choice((3,3,6))); S.run()
        for a,(x,y) in ineq(S.c,n,len(E),g,k,b).items():
            if x>y: bad+=1; print('VIOLATED',a,x,y,'seed',seed,n,len(E),g,k,b,dict(S.c))
            if n>=20 and x/y>best.get(a,(0,))[0]: best[a]=(round(x/y,3),x,round(y,1),seed)
        for a,b in S.c.items(): tot[a]=tot.get(a,0)+b
        cnt+=1; seed+=1; size=max(size,n)
        if bad>12: break
    print(cnt,'graphs, largest',size,'violations',bad); print(tot)
    for a,v in best.items(): print(f'{a:42s} largest quotient {v[0]} ({v[1]} of {v[2]}, seed {v[3]})')
