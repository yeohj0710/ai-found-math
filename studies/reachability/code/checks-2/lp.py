import numpy as np, scipy.sparse as sp, sys, random, math
from scipy.optimize import linprog
def constraints(t):
    n=len(t); sa=sorted(range(n),key=lambda i:t[i:]); 
    lcp=[0]*(n+1)
    for a in range(1,n):
        i,j=sa[a-1],sa[a]; h=0
        while i+h<n and j+h<n and t[i+h]==t[j+h]: h+=1
        lcp[a]=h
    out={}
    def add(lo,hi,d):  # word = first d letters, occurrences sa[lo:hi]
        diff=np.zeros(n+1,int)
        s=np.array(sa[lo:hi]); np.add.at(diff,s,1); np.add.at(diff,s+d,-1)
        out[np.nonzero(np.cumsum(diff)[:n])[0].tobytes()]=1
    for a in range(n):   # leaves
        d=max(lcp[a],lcp[a+1] if a+1<n else 0)+1
        if sa[a]+d<=n: add(a,a+1,d)
    st=[(0,0)]           # (depth, left)
    for a in range(1,n+1):
        l=lcp[a] if a<n else -1; left=a-1
        while st and st[-1][0]>l:
            d,left=st.pop(); par=max(l,st[-1][0] if st else -1)
            if d>0: add(left,a,max(par,0)+1)
        if a<n and (not st or st[-1][0]<l): st.append((l,left))
    return [np.frombuffer(k,dtype=np.int64) for k in out]
def gf(t):
    t=list(t); n=len(t); rows=constraints(t)
    # drop dominated rows cheaply
    rows.sort(key=len); keep=[]; at=[[] for _ in range(n)]; 
    sets=[]
    for r in rows:
        s=set(r.tolist()); dom=any(sets[k]<=s for p in r for k in at[p])
        if dom: continue
        sets.append(s); at[r[0]].append(len(sets)-1); keep.append(r)
    A=sp.csr_matrix((-np.ones(sum(map(len,keep))),(np.repeat(np.arange(len(keep)),[len(r) for r in keep]),np.concatenate(keep))),shape=(len(keep),n))
    x=linprog(np.ones(n),A_ub=A,b_ub=-np.ones(len(keep)),bounds=(0,1),method='highs')
    return x.fun,len(keep),x.x
if __name__=='__main__':
    # sanity: brute force LP on random short strings
    for _ in range(150):
        n=random.randint(1,11); t=[random.randint(1,random.choice([1,2,3])) for _ in range(n)]
        R=[]
        for i in range(n):
            for j in range(i+1,n+1):
                w=t[i:j]; r=[0]*n
                for a in range(n-len(w)+1):
                    if t[a:a+len(w)]==w:
                        for b in range(a,a+len(w)): r[b]=-1
                R.append(r)
        z=linprog([1]*n,A_ub=R,b_ub=[-1]*len(R),bounds=(0,1)).fun
        assert abs(z-gf(t)[0])<1e-6,(t,z)
    print('LP reduction agrees with the full LP on 150 strings')
    fib=[1];f2=[1,2]
    while len(f2)<600: fib,f2=f2,f2+fib
    tm=[bin(i).count('1')%2+1 for i in range(512)]
    print('fib',gf(f2)[0],'tm',gf(tm)[0])
    random.seed(3)
    print('  g levels   n  info_bits  gamma_f  gamma_f/g  info/(gamma_f lg n)')
    for g,L in [(4,4),(4,6),(4,8),(8,4),(8,6),(8,7),(16,3),(16,5),(16,6),(32,3),(32,5),(64,3),(64,4)]:
        for kind in ['map','perm']:
            x=[[i+1] for i in range(g)]
            for _ in range(L):
                rho=[random.randrange(g) for _ in range(g)] if kind=='map' else random.sample(range(g),g)
                x=[x[j]+x[rho[j]] for j in range(g)]
            t=sum(x,[]); n=len(t); info=L*(g*math.log2(g) if kind=='map' else math.log2(math.factorial(g)))
            v=gf(t)[0]; print(f'{g:3} {L:3} {n:6} {info:9.0f} {v:9.2f} {v/g:8.2f} {info/(v*math.log2(n)):8.3f} {kind}',flush=True)
