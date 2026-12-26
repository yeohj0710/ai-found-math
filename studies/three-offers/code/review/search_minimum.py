# direct attack on the theorem itself: minimise V/M over three independent finite distributions
import numpy as np,time
from scipy.optimize import minimize
rng=np.random.default_rng(5);t0=time.time()
def val(x,n):
    x=x.reshape(3,2,n);v=np.exp(np.clip(x[:,0],-30,14));v[:,0]*=(x[:,0,0]>-8);p=np.exp(x[:,1]-x[:,1].max(1,keepdims=True));p/=p.sum(1,keepdims=True)
    T=lambda i,t:(p[i]*np.maximum(v[i],t)).sum()
    m=[T(i,0) for i in range(3)];V=0
    for i,j,k in((0,1,2),(1,0,2),(2,0,1)):V=max(V,T(i,max(T(j,m[k]),T(k,m[j]))))
    s=np.unique(v);F=np.ones(len(s))
    for i in range(3):F*=(p[i][None]*(v[i][None]<=s[:,None])).sum(1)
    return V/(s*np.diff(np.r_[0,F])).sum()
best=9;cnt=0
while time.time()-t0<50:
    n=int(rng.integers(2,6));x=np.stack([rng.normal(0,2,(3,n)),rng.normal(0,2.5,(3,n))],1).ravel()
    if rng.random()<.4:x[0]=-9
    r=minimize(val,x,args=(n,),method='Nelder-Mead',options=dict(maxiter=2500,xatol=1e-8,fatol=1e-12,adaptive=True));cnt+=1
    if r.fun<best:best=r.fun;print(cnt,'best V/M',best,'atoms',n,flush=True)
print('starts',cnt,'min',best)
