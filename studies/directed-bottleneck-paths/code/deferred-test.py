"""One-core adversarial trace checks for the deferred minimax rule. No libraries."""
from itertools import permutations
from random import Random
from functools import lru_cache
from collections import Counter
import sys
S=Counter()
def bits(z):
    while z:
        t=z&-z
        yield t.bit_length()-1
        z-=t

def check(n,es,lim,depth,rand=None):
    S['graphs']+=1
    oo=len(es)+1
    allv=(1<<n)-1
    out=[[] for _ in range(n)]
    inc=[[] for _ in range(n)]
    for w,(i,j) in enumerate(es,1):
        out[i].append((j,w))
        inc[j].append((i,w))
    @lru_cache(None)
    def flood(m,roots,t):
        a=roots&m
        while True:
            old=a
            for u in bits(old):
                for v,w in out[u]:
                    if w<t and (m>>v)&1:a|=1<<v
            if a==old:return a
    opt=[oo]*n
    for t in range(1,oo+1):
        for u in bits(flood(allv,1,t)):
            opt[u]=min(opt[u],t-1)
    def audit(m,a,st):
        for u in bits(m):
            assert a[u]>=opt[u]
            best=0 if u==0 else min([w for v,w in inc[u] if not (m>>v)&1]+[oo])
            if best!=a[u] and best!=oo:
                assert best<a[u] and any(q==u and z==best for _,q,z,_ in st)
        for t in range(1,min(min(a),st[-1][0] if st else oo)+1):
            for u in bits(m):
                if opt[u]<t:
                    cone=flood(m,1<<u,t)
                    assert cone.bit_count()<=lim and any((cone&~z)==0 for _,_,_,z in st)
                    S['hidden']+=1
    def remove(m,a,st,t,z,ordinary):
        assert z
        S['ordinary' if ordinary else 'close']+=1
        assert all(opt[i]<=t if ordinary else opt[i]<t for i in bits(z))
        if ordinary and any(opt[i]<t for i in bits(z)): S['hidden-ordinary']+=1
        rest=m^z
        b=list(a)
        for i in bits(z):
            b[i]=oo
            for j,w in out[i]:
                if rest>>j&1:
                    assert w>t if ordinary else w>=t
                    if w<b[j]:b[j]=w
        left=z
        while left:
            u=next(bits(left))
            scc=sum(1<<v for v in bits(flood(z,1<<u,t)) if (flood(z,1<<v,t)>>u)&1)
            if scc.bit_count()>lim:
                S['large']+=1
                assert ordinary and all(opt[i]==t for i in bits(scc))
            left^=scc
        return rest,tuple(b)
    def recover(batches):
        S['backward']+=1
        answer=[oo]*n
        when={v:j for j,(_,mask,_) in enumerate(batches) for v in bits(mask)}
        for ix in reversed(range(len(batches))):
            t,z,ordinary=batches[ix]
            left=z
            while left:
                for u in bits(left):
                    comp=sum(1<<v for v in bits(flood(z,1<<u,t)) if (flood(z,1<<v,t)>>u)&1)
                    if all(w>=t or not ((left^comp)>>v&1) for i in bits(comp) for v,w in inc[i]):break
                else:raise AssertionError('no source SCC')
                if comp.bit_count()>lim:
                    assert ordinary
                    for i in bits(comp):answer[i]=t
                else:
                    for i in bits(comp):
                        answer[i]=0 if i==0 else min([(w if when.get(v,ix)<ix else max(w,answer[v])) for v,w in inc[i] if w<t and not (comp>>v)&1]+[t if ordinary else oo])
                    todo=comp
                    while todo:
                        i=min(bits(todo),key=answer.__getitem__)
                        todo^=1<<i
                        for j,w in out[i]:
                            if w<t and todo>>j&1:answer[j]=min(answer[j],max(w,answer[i]))
                left^=comp
        assert answer==opt,(es,batches,answer,opt)
    def go(m,a,st,trail):
        audit(m,a,st)
        S['states']+=1
        B=st[-1][0] if st else oo
        A=min(a)
        if not st and A==oo:
            assert all(opt[i]==oo for i in bits(m))
            recover(trail)
            return
        work=[]
        if A<B:
            z=flood(m,1<<a.index(A),A+1)
            work.append(('take',A,z,0))
        if len(st)<depth:
            for q in bits(m):
                cost=a[q]
                for C in range(cost+1,B+1):
                    z=flood(m,1<<q,C)
                    if z.bit_count()>lim:break
                    work.append(('hide',C,z,q))
        if st:
            _,q,w,z=st[-1]
            for C in range(min(A,B)+1):
                start=(1<<q if w<C else 0)&m
                due=sum(1<<v for v in bits(m) if opt[v]<C)
                wanted={start,due}
                if not rand or n<=4:
                    for v in bits(due):wanted.add(start|(1<<v))
                for y in {flood(m,s,C) for s in wanted}:work.append(('pop',C,y,q))
        if rand:
            # Ensure progress on traces permitting vacuous repeated partial returns.
            if len(trail)+S['local']>5*n:work=[x for x in work if x[0]!='hide']
            work=[rand.choice(work)]
        for op,t,z,q in work:
            b=list(a)
            if op=='take':
                mm,aa=remove(m,a,st,t,z,True)
                go(mm,aa,st,trail+[(t,z,True)])
            elif op=='hide':
                S['hide']+=1
                S['local']+=1
                b[q]=oo
                go(m,tuple(b),st+((t,q,a[q],z),),trail)
            else:
                S['full' if t==B else 'partial']+=1
                if z:mm,aa=remove(m,a,st,t,z,False)
                else:mm,aa=m,a
                b=list(aa)
                if (mm>>q)&1:
                    assert st[-1][2]>=t
                    b[q]=min(b[q],st[-1][2])
                    S['restore']+=1
                go(mm,tuple(b),st[:-1],trail+([(t,z,False)] if z else []))
    if rand:
        S['local']=0
        go(allv,(0,)+(oo,)*(n-1),(),[])
    else:
        # Keep exact state DAG, including prior batches, to merge partial-return loops.
        unwrapped=go
        seen=set()
        def visited(m,a,st,trail):
            key=(m,a,st,tuple(trail))
            if key in seen:return
            seen.add(key)
            unwrapped(m,a,st,trail)
        go=visited
        go(allv,(0,)+(oo,)*(n-1),(),[])
    flood.cache_clear()
def main():
    if sys.argv[1]=='all':
        n=int(sys.argv[2])
        choices=[(i,j) for i in range(n) for j in range(n) if i!=j]
        for l in range(0,len(choices)+1):
            for es in permutations(choices,l):
                for r in range(1,n+1):check(n,es,r,min(3,n))
            print(l,dict(S),flush=True)
    else:
        rng=Random(int(sys.argv[2]))
        for _ in range(int(sys.argv[3])):
            n=rng.randrange(3,12)
            es=[(i,j) for i in range(n) for j in range(n) if i!=j and rng.random()<0.32]
            rng.shuffle(es)
            check(n,es,rng.randint(1,n),6,rng)
        print(dict(S))
if __name__=='__main__':main()
