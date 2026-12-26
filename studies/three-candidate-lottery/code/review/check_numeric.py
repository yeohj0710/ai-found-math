# Second review of the lottery theorem; written from the definitions, shares no code with the main checks. (a) metric LP vs the six conditions, (b) D3(*), (c) K*(D3(K)-D3(*))
import numpy as np,itertools,time
from scipy.optimize import linprog,minimize
rng=np.random.default_rng(7);R=list(itertools.permutations(range(3)))
def ratio_metric(P,p):  # worst expected cost/opt over all pseudometrics: d(v,c) with quadrangle inequality, one voter per ranking
    V=[k for k in range(6) if P[k]>1e-12];n=len(V);best=0
    ix=lambda a,c:a*3+c
    A=[];
    for a,k in enumerate(V):
        r=R[k]
        for x,y in((r[0],r[1]),(r[1],r[2])):
            z=np.zeros(3*n);z[ix(a,x)]=1;z[ix(a,y)]=-1;A.append(z)
    for a in range(n):
        for b in range(n):
            if a!=b:
                for x in range(3):
                    for y in range(3):
                        if x!=y:
                            z=np.zeros(3*n);z[ix(a,x)]+=1;z[ix(a,y)]-=1;z[ix(b,x)]-=1;z[ix(b,y)]-=1;A.append(z)
    w=np.array([P[k] for k in V]);cost=np.zeros(3*n)
    for a in range(n):
        for x in range(3):cost[ix(a,x)]=w[a]*p[x]
    for o in range(3):
        E=np.zeros((1,3*n))
        for a in range(n):E[0,ix(a,o)]=w[a]
        s=linprog(-cost,A_ub=np.array(A),b_ub=np.zeros(len(A)),A_eq=E,b_eq=[1],bounds=(0,None),method='highs')
        if s.status==3:return np.inf
        best=max(best,-s.fun)
    return best
def MT(P):
    M=np.zeros((3,3));t=np.zeros(3);l=np.zeros(3)
    for k,r in enumerate(R):
        t[r[0]]+=P[k];l[r[2]]+=P[k]
        for i in range(3):
            for j in range(i+1,3):M[r[i],r[j]]+=P[k]
    return M,t,l
def cond(M,t,l,p):
    with np.errstate(all='ignore'):return 1+max((2*(p@M.T)/(1-t)).max(),(2*l*p/(1-l)).max())
d=0
for _ in range(40):
    P=rng.dirichlet(np.ones(6)*.7);p=rng.dirichlet(np.ones(3));M,t,l=MT(P);d=max(d,abs(ratio_metric(P,p)-cond(M,t,l,p)))
print('(a) max |metric LP - six conditions| over 40 random cases',d)
def ustar(P):
    M,t,l=MT(P)
    s=linprog([-1]*3,A_ub=np.vstack([M,np.diag(l)]),b_ub=np.r_[1-t,1-l],bounds=(0,None),method='highs');return 0 if s.status else -2/s.fun
def grid(K):return np.array([(i,j,K-i-j) for i in range(K+1) for j in range(K+1-i)])/K
def uK(P,G):
    M,t,l=MT(P);a=2*(G@M.T)/np.maximum(1-t,1e-12);b=2*G*l/np.maximum(1-l,1e-12);return np.maximum(a.max(1),b.max(1)).min()
soft=lambda x:np.exp(x-x.max())/np.exp(x-x.max()).sum()
t0=time.time();S=rng.dirichlet(np.ones(6)*.5,4000);v=[ustar(P) for P in S];top=S[np.argsort(v)[-6:]];best=0
for P in top:
    r=minimize(lambda x:-ustar(soft(x)),np.log(P+1e-6),method='Nelder-Mead',options=dict(maxiter=900,xatol=1e-7,fatol=1e-11))
    if -r.fun>best:best=-r.fun;B=soft(r.x)
print('(b) D3(*) by global search',1+best,'support',np.round(np.sort(B)[::-1],4),round(time.time()-t0),'s')
U=1.026128092909359;al,b0=0.473356,0.423961
base=np.zeros(6);base[R.index((0,2,1))]=al;base[R.index((1,2,0))]=b0;base[R.index((2,1,0))]=1-al-b0
for K in(1,2,3,5,10,20,40,80):
    G=grid(K);m=0;C=[]
    n=20000 if K<=10 else 4000 if K<=20 else 1200
    for P in itertools.chain(rng.dirichlet(np.ones(6)*.5,n//2),(soft(np.log(base+1e-9)+rng.normal(0,1.5/K,6)) for _ in range(n//2))):C.append((uK(P,G),tuple(P)))
    C.sort(reverse=True)
    for f,P in C[:4]:
        for sc in(.3,.03):
            r=minimize(lambda x:-uK(soft(x),G),np.log(np.array(P)+1e-9),method='Nelder-Mead',options=dict(maxiter=500 if K<=20 else 250,initial_simplex=np.log(np.array(P)+1e-9)+np.vstack([np.zeros(6),np.eye(6)*sc])));f=max(f,-r.fun)
        m=max(m,f)
    print('(c) K',K,'D3(K)>=%.5f'%(1+m),'formula upper %.5f'%(1+U+U/K),'lower %.5f'%(1+U+U/K-.505/K**2),'K*gap %.4f'%(K*(m-U)),round(time.time()-t0),'s',flush=True)
