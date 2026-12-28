# the queue of Appendix C with small capacities: buckets, median splits, whole buckets moved on a partial return, handles by links with path compression
import random,sys,time,bisect
INF=10**18
class Node:
    __slots__=('p','lev','b')
    def __init__(s,lev,b): s.p=None;s.lev=lev;s.b=b
class Buck:
    __slots__=('r','end','root')
    def __init__(s,lev,end,recs): s.r=set(recs);s.end=end;s.root=Node(lev,s)
class Fr:
    def __init__(s,lev,cap): s.lev=lev;s.cap=cap;s.B=[]
F=16
def run(seed,st):
    r=random.Random(seed);top=r.choice([2,3,4]);I0=r.choice([2,4,8]);cap=[I0*F**i for i in range(top+1)]
    stack=[Fr(top,INF)];node={};own=[0]*0;cnt=dict(ins=0,find=0,steps=0,scan=0,buck=0,moved=0,maxb=0)
    where={}                               # reference: key -> frame
    def find(k):
        x=node[k];path=[];cnt['find']+=1
        while x.p is not None: assert x.p.lev>x.lev; path.append(x); x=x.p; cnt['steps']+=1
        for y in path: y.p=x
        node[k]=path and node[k] or node[k]
        return x.b
    def mk(f,end,recs):
        b=Buck(f.lev,end,recs);cnt['buck']+=1
        for k in recs: node[k]=b.root
        return b
    def insert(k,count=True):
        i=max(i for i,f in enumerate(stack) if f.cap>k); f=stack[i]; where[k]=f; cnt['ins']+=count
        if f.lev==0: f.B.append(k); node[k]=None; return
        j=next((j for j,b in enumerate(f.B) if b.end>k),None)
        if j is None:
            if f.B: f.B[-1].end=f.cap;j=len(f.B)-1
            else: f.B.append(mk(f,f.cap,[]));j=0
        b=f.B[j];b.r.add(k);node[k]=b.root;K=cap[f.lev-1]
        if len(b.r)>K:
            L=sorted(b.r);cnt['scan']+=len(L);h=K//2; f.B[j:j+1]=[mk(f,L[h],L[:h]),mk(f,b.end,L[h:])]
    def delete(k):
        f=where.pop(k)
        if f.lev==0: f.B.remove(k)
        else:
            b=find(k); assert b in f.B and k in b.r; b.r.discard(k)
            if not b.r: f.B.remove(b)
        node.pop(k)
    def check():
        for f in stack:
            if f.lev==0: continue
            e=[b.end for b in f.B]; assert e==sorted(set(e)) and (not e or e[-1]<=f.cap); lo=-1
            for b in f.B:
                assert b.r and len(b.r)<=cap[f.lev-1] and all(lo<=k<b.end for k in b.r); lo=b.end
            cnt['maxb']=max(cnt['maxb'],len(f.B))
    free=iter(r.sample(range(1,10**6),60000)); low=0
    def newkey(lo):
        for k in free:
            if k>=lo and k not in where: return k
    def go(depth,budget):                 # one frame; the adversary inserts and deletes, a partial return hands back the rest
        nonlocal low
        f=stack[-1]
        for _ in range(r.randint(1,budget)):
            for _ in range(r.choice([0,1,3,9])):
                k=newkey(low)
                if k: insert(k)
            for _ in range(r.choice([0,0,1,4])):
                if where: delete(r.choice(list(where)))
            if r.random()<.1: check()
            if f.lev==0:
                if not f.B: break
                k=min(f.B);assert k==min(where);low=k;delete(k);continue
            if not f.B: break
            b=f.B.pop(0);C=b.end;P=set(b.r); assert P=={k for k in where if k<C},'pull'; cnt['scan']+=len(P)
            for k in P: del where[k];node.pop(k)
            ch=Fr(f.lev-1,C);stack.append(ch)
            for k in sorted(P,key=lambda k:r.random()):
                if ch.lev==0 or r.random()<.9:
                    insert(k,ch.lev>0)
            go(depth+1,budget)
            stack.pop()                    # return; rest moves up
            if ch.lev==0:
                for k in list(ch.B): del where[k]; insert(k,False)
            elif ch.B:
                K=cap[f.lev-1];new=[];cur=None
                for c in ch.B:
                    assert c.end<=C
                    if cur is None or len(cur.r)+len(c.r)>K//2: cur=Buck(f.lev,c.end,());cnt['buck']+=1;new.append(cur)
                    cur.r|=c.r;cur.end=c.end;c.root.p=cur.root;cnt['moved']+=1
                    for k in c.r: where[k]=f
                assert all(b.end>C for b in f.B),'endpoint'
                f.B[:0]=new
            if r.random()<.3: check()
    for _ in range(r.randint(1,200)): insert(newkey(0))
    go(0,r.choice([3,6,12])); check()
    for a in cnt: st[a]=max(st.get(a,0),cnt[a]) if a=='maxb' else st.get(a,0)+cnt[a]
if __name__=='__main__':
    t0=time.time();n=0;st={};err={};sd=int(sys.argv[1])*10**6
    while time.time()-t0<float(sys.argv[2]):
        sd+=1
        try: run(sd,st);n+=1
        except AssertionError as e: err.setdefault(repr(e),[]).append(sd)
    print('runs',n,'errors',{a:(len(b),b[:2]) for a,b in err.items()},st,'links per find %.2f'%(st['steps']/max(1,st['find'])))
