"""Separate check written from the definitions. Imports nothing from checks-1."""
import random, math, itertools
from fractions import Fraction
rnd=random.Random(2026)
MAXR={'steps':0,'phr':0,'ch':0,'l4':0,'c3':0}
def pieces(P,sites):  # number of maximal translation runs of a map on a set of consecutive sites
    s=sorted(sites); c=0
    for i,x in enumerate(s):
        if i==0 or s[i-1]!=x-1 or P[x]!=P[s[i-1]]+1: c+=1
    return c
def random_scheme(n):
    """random valid bidirectional scheme: phrases + a string determined by it"""
    while True:
        cuts=sorted(set([0]+[rnd.randrange(n) for _ in range(rnd.randrange(1,max(2,n//3)))]))+[n]
        ph=[];par=[None]*n
        for a,b in zip(cuts,cuts[1:]):
            l=b-a
            if l==1 and rnd.random()<.6: ph.append((a,1,None));continue
            q=rnd.randrange(0,n-l+1)
            if q==a:
                for i in range(a,b): ph.append((i,1,None))
                continue
            ph.append((a,l,q))
            for i in range(l): par[a+i]=q+i
        ok=True
        for x in range(n):
            y=x;c=0
            while par[y] is not None and c<=n: y=par[y];c+=1
            if c>n: ok=False;break
        if ok: return ph,par
def contour(ph,par):
    n=len(par);kids=[[] for _ in range(n)]
    for idx,(a,l,q) in enumerate(ph):
        if q is not None:
            for i in range(l): kids[q+i].append(a+i)   # phrase order
    S={}
    for v in range(n):
        prev=v
        for c in kids[v]: S[prev]=c; prev=n+c
        S[prev]=n+v
        if par[v] is None: S[n+v]=v
    assert sorted(S.values())==list(range(2*n))
    c=sum(p[2] is not None for p in ph);s=len(ph)-c
    assert pieces(S,range(2*n))<=1+3*c+s
    MAXR['c3']=max(MAXR['c3'],pieces(S,range(2*n))/(1+3*c+s))
    T={}
    for v in range(n):
        y=S[v]
        while y>=n: y=S[y]
        T[v]=y
    return [T[i] for i in range(n)],[v for v in range(n) if par[v] is None],c,s
def first_return(T,U):
    R={}
    for x in U:
        y=T[x]
        while y not in U: y=T[y]
        R[x]=y
    return R
def comps(U):
    return sum(1 for x in U if x-1 not in U)
def A(D,r,n):
    return {x for y in D for x in range(max(0,y-r+1),min(n,y+r))}
def direct(T,D,I):
    J=list(I);Ds=set(D)
    while not Ds.intersection(J):
        J=[T[x] for x in J]
        assert all(b==a+1 for a,b in zip(J,J[1:]))
    return J[0]-I[0]
def lemma5(T,D,d,r,w):
    n=len(T);a=-(-d//r);Ad=A(D,d,n);Ar=A(D,r,n);k=len(D)
    P=first_return(T,Ad)
    # domain pieces, refined
    runs=[];s=sorted(Ad)
    for i,x in enumerate(s):
        if i==0 or s[i-1]!=x-1 or P[x]!=P[x-1]+1 or ((x in Ar)!=(x-1 in Ar)) or len(runs[-1])>=d: runs.append([x])
        else: runs[-1].append(x)
    rule={};pc={}
    def put(x,disp,tag):
        if x not in rule: rule[x]=(disp,tag)
    slack={}
    for ri,I in enumerate(runs):
        if I[0] in Ar: continue
        L=len(I)
        for i,x in enumerate(I): pc[x]=ri; slack[x]=(i,L-1-i)
        for J in (I[:r],I[-r:]):
            disp=direct(T,D,J)
            for x in J: put(x,disp,'e')
        t=[w[x] for x in I]
        def best(t):
            b=(0,1)
            for p in range(1,r+1):
                m=min(p,len(t))
                while m<len(t) and t[m]==t[m-p]: m+=1
                b=max(b,(m,p),key=lambda z:z[0])
            return b
        m,p=best(t)
        for x in I[:m]: put(x,-p*(r//p),'p')
        m,p=best(t[::-1])
        for x in I[L-m:]: put(x,p*(r//p),'s')
    todo={x for x in Ad if x not in Ar and x not in rule}
    W=[];choices=0
    # loop: find gap of 2a+1 consecutive unhandled visits, random order
    starts=list(todo);rnd.shuffle(starts)
    changed=True
    while changed:
        changed=False
        for x0 in starts:
            path=[x0];ok=x0 not in rule
            while ok and len(path)<2*a+1:
                y=P[path[-1]]
                if y in Ar or y in rule: ok=False
                path.append(y)
            if not ok: continue
            for i in range(len(path)):
                for j in range(i): assert abs(path[i]-path[j])>r,'section 6'
            x=path[a];assert min(slack[x])>=r
            full=list(range(x-r,x+r+1))
            assert all(pc[z]==pc[x] for z in full)
            wit=path[a:2*a+1]
            for z in wit:
                for z2 in W: assert abs(z-z2)>r,'section 7'
            W+=wit;choices+=1
            for c in range(0,len(full),r):
                J=full[c:c+r];disp=direct(T,D,J)
                for y in J: put(y,disp,'c')
            changed=True
    assert choices*(a+1)<=k*(2*a+1)
    out={}
    for x in Ad-Ar:
        out[x]=(x+rule[x][0]) if x in rule else P[x]
        assert w[out[x]]==w[x] and out[x]!=x and out[x] in Ad
    ms=0
    for x in out:
        y=x;c=0
        while y not in Ar: y=out[y];c+=1; assert c<=4*a+2
        ms=max(ms,c)
    ph=pieces(out,out.keys()) if out else 0
    MAXR['steps']=max(MAXR['steps'],ms/(4*a+2));MAXR['phr']=max(MAXR['phr'],ph/k);MAXR['ch']+=choices
    return out
def run_struct(N):
    for it in range(N):
        n=rnd.randrange(2,130)
        ph,par=random_scheme(n)
        T,marks,c,s=contour(ph,par)
        root=[0]*n
        for x in range(n):
            y=x
            while par[y] is not None:y=par[y]
            root[x]=y
        # coarsen letters: tree -> few letters (makes accidental periods)
        w=[rnd.Random(root[x]*7+it).randrange(rnd.choice([1,2,3,50])) if False else (root[x]*2654435761>>7)%rnd_sig(it) for x in range(n)]
        structure(T,marks,w)
def rnd_sig(it): return [1,2,3,10**9][it%4]
def structure(T,marks,w):
    n=len(T)
    U={x for x in range(n) if rnd.random()<.5} | set(marks)
    kp=pieces(T,range(n));R=first_return(T,U)
    assert pieces(R,U)<=comps(U)+(kp-1)+2*comps(U)
    D=set(marks)|{x for x in range(n) if x==0 or T[x]!=T[x-1]+1}
    if rnd.random()<.3: D|={rnd.randrange(n)}
    for d,r in [(rnd.randrange(2,n+2),0) for _ in range(2)]:
        r=rnd.randrange(1,d); lemma5(T,D,d,r,w)
alpha=(math.isqrt(5*10**60)-10**30)/(2*10**30)
def fl(i): # floor(i*alpha) exact
    return (math.isqrt(5*i*i)-i)//2 if i else 0
def rot(l): return [fl(i+1)-fl(i) for i in range(l)]
def ranks(l):
    B=10**40;s5=math.isqrt(5*B*B)
    th=[(i*(s5-B)//2)%B for i in range(l)]
    o=sorted(range(l),key=lambda i:th[i]);R=[0]*l
    for a,i in enumerate(o):R[i]=a
    return o,R
def lemma7(maxl):
    for l in range(2,maxl):
        w=rot(l);o,R=ranks(l);S=[o[(R[i]+1)%l] for i in range(l)]
        assert pieces(S,range(l))<=3
        lit={i for i in range(l) if w[S[i]]!=w[i] or S[i]==0}
        rest=[i for i in range(l) if i not in lit]
        assert len(lit)==2 and len(lit)+(pieces(S,rest) if rest else 0)<=5
        for i in range(l):
            y=i;c=0
            while y not in lit: y=S[y];c+=1;assert c<=l
def factors(l):
    w=rot(l);o,R=ranks(l);mx=0;my=0
    for i in range(l):
        for j in range(i+1,l):
            s=0
            while j+s<l and w[i+s]==w[j+s]: s+=1
            if s:
                assert max(abs(R[i+t]-R[j+t]) for t in range(s))*s<=18*l; assert s<=18*(j-i)
                mx=max(mx,abs(R[i]-R[j])*s/l);my=max(my,s/(j-i))
    return mx,my
def f(a): return 0 if a<=0 else math.log(1+a)+a*math.log(1+1/a)+min(1,a)*math.log(2)
def lemma6(lines): # list of depth tuples
    s=sum(map(len,lines));W=W1=0;H=sum(map(sum,lines))/s
    for L in lines:
        n=len(L)
        for i,d in enumerate(L):
            c=min([i+1,n-i]+[abs(i-j) for j in range(n) if L[j]<d]);W+=c
            if d==1:W1+=c
    lhs=sum(len(L)*math.log(len(L)) for L in lines)/s
    mid=f(2*W1/s)+((H-1)*f(2*(W-W1)/(s*(H-1))) if H>1 else 0)
    assert lhs<=mid+1e-9 and mid<=H*f(2*W/(s*H))+1e-9
    return lhs/mid
def code_text(n,sigma,k):
    e=1
    while sigma**e<2*k:e+=1
    Q=11+4*e;tot=n//Q;w=[]
    for j in range(k):
        for b in rot(tot//k+(j<tot%k)):
            v=2*j+b;c=[1,1,1,1,0,1,1,0]
            for i in range(e): c+=[0,v%sigma,0,bin(i).count('1')%2];v//=sigma
            w+=c+[0,0,0]
    w+=w[:n-len(w)]
    return w,Q
def code_props(n,sigma,k):
    w,Q=code_text(n,sigma,k);mper=0;mrev=0
    # periods: extension with shift p
    for p in range(1,n):
        run=0
        for i in range(n-p):
            run=run+1 if w[i]==w[i+p] else 0
            if run: 
                l=run+p; assert l<=108*p; mper=max(mper,l/p)
                if run>=2*Q: assert p%Q==0
    # reversed matches: longest common factor of w and reverse(w)
    v=w[::-1];prev=[0]*(n+1)
    for i in range(n):
        cur=[0]*(n+1)
        for j in range(n):
            if w[i]==v[j]: cur[j+1]=prev[j]+1;mrev=max(mrev,cur[j+1])
        prev=cur
    assert mrev<2*Q
    return mper,mrev/Q
if __name__=='__main__':
    run_struct(12000);print('random schemes',MAXR)
    for l in (30,89,144,233,300):
        w=rot(l);o,R=ranks(l);S=[o[(R[i]+1)%l] for i in range(l)]
        # same-letter permutation: rotate inside each letter class
        z=w.count(0);T=[o[(R[i]+1)] if R[i]+1<z else (o[0] if R[i]+1==z else (o[R[i]+1] if R[i]+1<l else o[z])) for i in range(l)]
        for _ in range(40): structure(T,[o[0],o[z]],w)
    print('with rotation words',MAXR)
    lemma7(1200);print('lemma7 ok to 1199')
    print('factors',[factors(l) for l in (50,144,377)])
    b=0
    for n in range(1,8):
        for L in itertools.product(range(1,5),repeat=n): b=max(b,lemma6([L]))
    for _ in range(30000):
        ls=[tuple(rnd.choice([1,1,2,3,5,9]) if rnd.random()<rnd.choice([.1,.6]) else rnd.randrange(2,12) for _ in range(rnd.randrange(1,40))) for _ in range(rnd.randrange(1,4))];b=max(b,lemma6(ls))
    print('lemma6 tightest lhs/mid',b)
    print('code',[code_props(*z) for z in ((700,2,3),(900,3,4),(1000,2,9),(800,5,2))])
