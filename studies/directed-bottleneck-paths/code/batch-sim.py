"""Independent small stack simulator with a direct ordered-prefix implementation."""
from random import Random
from collections import Counter
from heapq import heappop, heappush
from itertools import count
import sys

stats = Counter()
def sample(n, given, levels, capsize, budget, rng):
    # The prefix caps are recomputed directly. The grouping and queue costs are
    # not measured by this test. No real-to-integer conversion in the theorem
    # is inferred from using integer ties here.
    none = (float('inf'), 0)
    start = (-float('inf'), 0)
    edges = [(u,v,(w,i)) for i,(u,v,w) in enumerate(given)]
    out = [[] for _ in range(n)]
    incoming = [[] for _ in range(n)]
    for u,v,w in edges:
        out[u].append((v,w))
        incoming[v].append((u,w))
    d=[none]*n
    d[0]=start
    for _ in range(n):
        change=False
        for u,v,w in edges:
            b=max(w,d[u])
            if b<d[v]:
                d[v]=b
                change=True
        if not change:break
    def reach(front,allowed,ok):
        q=set(allowed).intersection(front)
        todo=list(q)
        for u in todo:
            for v,w in out[u]:
                if v in allowed and v not in q and ok(w):
                    todo.append(v)
                    q.add(v)
        return q
    alive=set(range(n))
    a={0:start}
    batches=[]
    history=[]
    def check(ceiling):
        for v in alive:
            proposals=[w for u,w in incoming[v] if u not in alive]
            if v==0:proposals.append(start)
            active_or_deferred=[a.get(v,none)]
            for _,saves in history:active_or_deferred.extend([w for i,w,U in saves if i==v])
            assert min(active_or_deferred)==min(proposals+[none])
        assert min(a.values(),default=none)>=ceiling
    def dispatch(Q,T,weak):
        assert all(h>=T for h,_ in history)
        check(T)
        if not Q:return
        for v in Q:
            if d[v]<T:
                cone=reach([v],alive,lambda w:w<T)
                assert any(cone<=U for h,s in history for i,w,U in s)
                assert len(cone)<=capsize
                if weak:stats['strict gain inside weak']+=1
            else:assert weak and d[v]==T
        batches.append((Q,T,weak))
        stats['batches']+=1
        stats['largest']=max(stats['largest'],len(Q))
        alive.difference_update(Q)
        for u in Q:
            a.pop(u,None)
            for v,w in out[u]:
                if v in alive:
                    assert w>T if weak else w>=T
                    a[v]=min(a.get(v,none),w)
    def frame(l,B):
        saved=[]
        total0=len(alive)
        assert min(a.values(),default=none)<B
        history.append((B,saved))
        promises=set()
        # Include the live seed and occasional further certified endpoints.
        for v,w in list(a.items()):
            if w<B:promises.add(v)
        loworder=list(promises)
        rng.shuffle(loworder)
        if l:
            overlap=set()
            for x in loworder:
                if x not in a:continue
                U=reach([x],alive,lambda w:w<B)
                promises.update(set(list(U)[:2]))
                if len(U)>capsize or overlap&U or not rng.randrange(4):continue
                for v in U:
                    if a.get(v,none)<B:saved.append((v,a.pop(v),U))
                overlap.update(U)
            if len(saved)>1:stats['multi hidden']+=1
            if any(U&V for _,p in history[:-1] for _,_,U in p for _,_,V in saved):
                stats['overlap ancestor']+=1
        full=True
        C=B
        while any(w<B for w in a.values()):
            order=sorted((w,u) for u,w in a.items() if w<B)
            if l==0:
                cut,x=order[0]
                Q=reach([x],alive,lambda w:w<=cut)
                dispatch(Q,cut,True)
            else:
                step=min(len(order),1+rng.randrange(1+(1<<min(5,l))))
                threshold=B if step==len(order) else order[step][0]
                cut,handoff=frame(l-1,threshold)
                promises.update(handoff)
            if total0-len(alive)>=budget*(2**l):
                full=False
                C=cut
                stats['partial']+=1
                stats['overshoot']=max(stats['overshoot'],(total0-len(alive))//(budget*(2**l)))
                break
        seeds={v for v,w,_ in saved if w<C}
        if full:
            seeds.update(promises)
        Q=reach(seeds,alive,lambda w:w<C)
        dispatch(Q,C,False)
        for i,w,_ in saved:
            if i in alive:
                assert not full and w>=C
                a[i]=min(a.get(i,none),w)
                stats['restored']+=1
        history.pop()
        check(C)
        assert len(alive)<total0
        if full:assert not promises&alive
        return C,set() if full else promises
    assert budget*2**levels>n
    frame(levels,none)
    assert all(d[v]==none for v in alive)
    tick={v:i for i,(Q,_,_) in enumerate(batches) for v in Q}
    result=[none]*n
    for ix in reversed(range(len(batches))):
        Q,T,weak=batches[ix]
        left=Q.copy()
        # For each remaining vertex find its internal reachable set and
        # determine a source strong component by direct pair tests.
        while left:
            inside={v:reach([v],left,lambda w:w<T) for v in left}
            u=min(left,key=lambda q:sum(q in V for V in inside.values()))
            S={v for v in inside[u] if u in inside[v]}
            assert all(w>=T or j not in left or j in S for i in S for j,w in incoming[i])
            if len(S)>capsize:
                assert weak
                for i in S:result[i]=T
                stats['large SCC']+=1
            else:
                heap=[]
                for i in S:
                    val=start if i==0 else (T if weak else none)
                    for j,w in incoming[i]:
                        if w<T and j not in S:
                            val=min(val,w if tick.get(j,ix)<ix else max(w,result[j]))
                    result[i]=val
                    heappush(heap,(val,i))
                while heap:
                    val,i=heappop(heap)
                    if val!=result[i]:continue
                    for j,w in out[i]:
                        if j in S and w<T and max(w,val)<result[j]:
                            result[j]=max(w,val)
                            heappush(heap,(result[j],j))
            left-=S
    assert result==d
    # Return to unrefined weights and verify the tight tree has all reachable heads.
    gr={0}
    walk=[0]
    for v in walk:
        for u,w in out[v]:
            if u not in gr and max(result[v][0],w[0])==result[u][0]:
                gr.add(u)
                walk.append(u)
    assert gr=={x for x in range(n) if d[x]<none}
    stats['instances']+=1

def main(seed,repeats):
    r=Random(seed)
    for i in range(repeats):
        n=r.randrange(4,31)
        edges=[]
        mode=i%5
        if mode==0:
            for v in range(2,n):
                edges.extend([(1,v,1),(v,1,1)])
            edges.append((0,1,500))
        elif mode==1:
            edges=[(0,j,r.randint(1,1000)) for j in range(1,n)]
            for j in range(1,n-1):
                if j%4!=0:edges.extend([(j,j+1,-2),(j+1,j,-3)])
        elif mode==2:
            for u in range(1,n):edges.extend([(u-1,u,r.randint(-5,5)),(u,u-1,r.randint(-5,5))])
        else:
            edges=[(r.randrange(n),r.randrange(n),r.randrange(-20,21)) for _ in range(r.randrange(n,5*n))]
        r.shuffle(edges)
        sample(n,edges,5,r.randint(1,min(9,n)),r.choice([1,1,2,3]),r)
    print(dict(sorted(stats.items())))
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]))
