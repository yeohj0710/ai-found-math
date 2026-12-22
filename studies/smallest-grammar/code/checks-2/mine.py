# independent referee code for the smallest-grammar manuscript (not derived from the supplied programs)
import random,sys,math
from collections import defaultdict
from fractions import Fraction
def scale(j): return Fraction(3,2)**j
class Parts:
    """nested partitions with full-history labels; labels are interned tuples"""
    def __init__(s,T,rng,w,extra=0,tries=6):
        s.T=T;n=len(T);s.n=n;s.names={};s.P=[];s.I=[];s.info=[]
        s.wt=0
        blocks=[(s.nm(('c',c)),i,i+1) for i,c in enumerate(T)]
        s.P.append(blocks);j=0
        while True:
            if scale(j)>=n:
                if extra<=0:break
                extra-=1
            u=math.floor(scale(j))
            out=[];i=0
            while i<len(blocks):
                a=blocks[i];k=i+1
                if a[2]-a[1]<=u:
                    while k<len(blocks) and blocks[k][0]==a[0]:k+=1
                out.append((s.nm(('r',j,a[0],k-i)),a[1],blocks[k-1][2]));i=k
            s.I.append(out)
            act=sorted({b[0] for b in out if b[2]-b[1]<=u})
            best=None
            for _ in range(tries):
                p=act[:];rng.shuffle(p);rk={x:i for i,x in enumerate(p)}
                g=s.group(out,u,rk)
                seen={};
                for a,b in g: seen[tuple(x[0] for x in out[a:b])]=b-a
                sc=sum(t*min(t,w)**2 for t in seen.values() if t>=3)
                if best is None or sc<best[0]:best=(sc,g)
            s.wt+=best[0]
            blocks=[(s.nm(('g',j)+tuple(x[0] for x in out[a:b])),out[a][1],out[b-1][2]) for a,b in best[1]]
            s.P.append(blocks);j+=1
    def nm(s,t): return s.names.setdefault(t,len(s.names))
    @staticmethod
    def group(out,u,rk):
        A=[b[2]-b[1]<=u for b in out];cuts=[0]
        for i in range(1,len(out)):
            if not(A[i-1] and A[i]): cuts.append(i);continue
            if i+1<len(out) and A[i+1] and rk[out[i][0]]<rk[out[i-1][0]] and rk[out[i][0]]<rk[out[i+1][0]]:cuts.append(i)
        cuts.append(len(out));return list(zip(cuts,cuts[1:]))
def encode(P,b,limit):
    """rules: list of rhs; terminals are negative; returns rules, stats"""
    rules=[];inv={v:k for k,v in P.names.items()}
    def add(r): rules.append(tuple(r));return len(rules)-1
    n=P.n;B=1.5**b;levels=[0]
    while scale(levels[-1])<n:levels.append(levels[-1]+b)
    assert levels[-1]<len(P.P)
    sym={x[0]:-1-P.T[x[1]] for x in P.P[0]};st=defaultdict(int)
    for lo,hi in zip(levels,levels[1:]):
        s=scale(lo);H=scale(hi)*Fraction(3,2)**b
        fine=P.P[lo];pos={x[1]:i for i,x in enumerate(fine)};end={x[2]:i+1 for i,x in enumerate(fine)}
        new={};D={};maxe={};req=[]
        for lab,x,y in P.P[hi]:
            if lab in new:continue
            row=[f[0] for f in fine[pos[x]:end[y]]]
            if len(row)==1:new[lab]=sym[row[0]];continue
            if y-x<=H:
                m=len(row);assert m<=9*(1+B*B)
                best=[0]+[10**9]*m;bk=[0]*(m+1)
                for q in range(1,m+1):
                    for p in range(q):
                        if (q-p==1 or tuple(row[p:q]) in D) and best[p]+1<best[q]:best[q]=best[p]+1;bk[q]=p
                def ref(t): return sym[t[0]] if len(t)==1 else D[t]
                if best[m]>limit:
                    st['fail']+=1
                    for l in range(2,m+1):
                        for p in range(m-l+1):
                            t=tuple(row[p:p+l])
                            if t not in D:D[t]=add((ref(t[:-1]),sym[t[-1]]));st['install']+=2
                    new[lab]=ref(tuple(row))
                else:
                    q=m;r=[]
                    while q:r.append(ref(tuple(row[bk[q]:q])));q=bk[q]
                    new[lab]=add(r[::-1]);st['short']+=len(r)
                continue
            # last merge
            t=inv[lab]
            while len(t)==3 and t[0]=='g' or t[0]=='r' and t[3]==1:t=inv[t[2]]
            assert lo<=t[1]<hi
            if t[0]=='g':
                k=len(t)-2;assert k>B
                new[lab]=add([sym[f] for f in row]);st['long']+=len(row)
            else:
                _,j,X,e=t;assert e>B;req.append((lab,j,X,e,row,y-x))
                maxe[(j,X)]=max(e,maxe.get((j,X),0));
        K=math.ceil(B);tab={}
        for lab,j,X,e,row,L in req:
            if (j,X) not in tab:
                piece=row[:len(row)//e];assert piece*e==row
                base=sym[piece[0]] if len(piece)==1 else add([sym[f] for f in piece]);st['base']+=len(piece)
                E=maxe[(j,X)];d={(1,0):base};i=0
                while K**i<=E:
                    for a in range(2,min(K,E//K**i)+1):
                        d[(a,i)]=add((d[(a-1,i)],d[(1,i)]));st['table']+=2
                    if (K,i) in d:d[(1,i+1)]=d[(K,i)]
                    i+=1
                tab[(j,X)]=d
            r=[];q=e;i=0
            while q:
                q,a=divmod(q,K)
                if a:r.append(tab[(j,X)][(a,i)])
                i+=1
            new[lab]=add(r);st['digit']+=len(r)
            R=scale(hi);cnt=0;z=R
            while z<L:cnt+=1;z*=Fraction(3,2)**b
            assert cnt>=1;st['maxdig']=max(st['maxdig'],len(r)/cnt)
        for lab in new: pass
        sym=new
    top=[sym[x[0]] for x in P.P[levels[-1]]];assert len(top)<=18
    add(top);st['top']=len(top)
    return rules,st
def expand(rules):
    e=[]
    for r in rules:
        x=[]
        for t in r:x+= [ -1-t ] if t<0 else e[t]
        e.append(x)
    return e[-1]
def words(rng):
    k=rng.randrange(8);
    def fib(m):
        a,b=[1],[0]
        while len(b)<m:a,b=b,b+a
        return b[:m]
    if k==0:return fib(rng.randrange(20,900))
    if k==1:return [bin(i).count('1')&1 for i in range(rng.randrange(20,900))]
    if k==2:return [rng.randrange(rng.choice([1,2,3,30])) for _ in range(rng.randrange(1,300))]
    if k==3:
        T=[]
        for _ in range(rng.randrange(1,9)):T+=[1]+[0]*rng.randrange(1,2**rng.randrange(1,8))
        return T
    if k==4:
        r=[rng.randrange(3) for _ in range(rng.randrange(1,12))];return r*rng.randrange(1,80)
    T=[rng.randrange(2) for _ in range(rng.randrange(2,20))]
    while len(T)<rng.randrange(60,900):
        a=rng.randrange(len(T));c=T[a:a+rng.randrange(1,len(T)+1)]
        T=T+c*rng.choice([1,1,2,5]) if k<7 else c+T
        if rng.random()<.3:T.append(rng.randrange(3))
    return T[:1200]
