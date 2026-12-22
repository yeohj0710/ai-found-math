"""Run with Python 3.10+ and the standard library. All examples are synthetic."""
from math import log, log1p, exp, sqrt, pi
from itertools import product

def logit(p):
    return log(p/(1-p))

def entropy(p):
    return -p*log(p)-(1-p)*log1p(-p)

def solve(lam, k=.05, a=.5, b=.9, sigma=2., mu=8., rho=.2):
    """Equal weights, centered logistic shocks, zero mean gap response."""
    m=(a+b)/2
    def slope(p):
        return k + lam*(entropy(p)+entropy(2*m-p)) - (b-2*m+p)
    if slope(m)>=-1e-14:
        p=q=m
        gap=0.
    else:
        lo,hi=a,m
        for _ in range(70):
            mid=(lo+hi)/2
            if slope(mid)<0:
                hi=mid
            else:
                lo=mid
        p=(lo+hi)/2
        q=2*m-p
        span=logit(q)-logit(p)
        gap=sigma*span/(1-lam*span)
        assert gap>0 and abs(slope(p))<1e-10
    t=(mu+(sigma+lam*gap)*logit(p))/(1-rho)
    return t,gap,p,q

def original(t,s,lam,k=.05):
    # E[(r-T)+] = scale * softplus((r-location)/scale).
    loc=8+.2*t
    scale=2+lam*s
    def loss(u,r):
        return scale*log1p(exp((r-loc)/scale))+u*(loc-r)
    return .4*loc+loss(.6,t)+loss(.9,t+s)+k*s

def check():
    cut=.15/(2*entropy(.7))
    print("critical lambda",cut,"critical sd",.15/(2*sqrt(.21)))
    pooled=original((8+2*logit(.7))/.8,0,0)
    print("lambda, t, t+s, gap, p, q, cost, gain over pooled")
    for lam in [0,.025,.05,.075,.10,cut,.15,.20]:
        t,s,p,q=solve(lam)
        j=original(t,s,lam)
        print(*(round(x,7) for x in (lam,t,t+s,s,p,q,j,pooled-j)))
        assert abs(p+q-1.4)<1e-12 and j<=pooled+1e-10
        assert (s<1e-9)==(lam>=cut-1e-12)
        for dt,ds in product([-.01,0,.01],repeat=2):
            if s+ds>=0:
                assert j<=original(t+dt,s+ds,lam)+1e-10
    n=0
    for i,h in product(range(21), range(11)):
        lam,k=i/100,h/40
        t,s,p,q=solve(lam,k)
        j=original(t,s,lam,k)
        # Different computation: evaluate the original objective on a calendar grid.
        grid=min(original(ti/4,si/4,lam,k) for ti in range(24,69) for si in range(33))
        assert j<=grid+1e-10 and grid-j<.01
        n+=1
    print("calendar grids verified:",n)
    # Sharp bounds with a two-point response coupled to the baseline event.
    for sign in [-1,1]:
        cases=[(.7,1),(.3,0)]
        d=lambda i: sign*.2*(.7-i)/sqrt(.21)
        assert abs(sum(w*d(i) for w,i in cases))<1e-12
        assert abs(sum(w*d(i)**2 for w,i in cases)-.04)<1e-12
        slope=-.15+2*sum(w*(.7-i)*d(i) for w,i in cases)
        print("extreme slope",slope)
        assert abs(slope-(-.15+sign*.4*sqrt(.21)))<1e-12
    print("OK")
if __name__=="__main__":
    check()

