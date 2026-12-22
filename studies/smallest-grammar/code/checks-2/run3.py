import sys,types,random,re
src=open('run2.py',encoding='utf8').read().split("if mode=='low':")[0]
sys.argv=['x','none','5'];exec(src)
def brute(T,M):
    n=len(T);bs=bytes(T);good=set();allw=set()
    for i in range(n):
        for j in range(i+1,n+1):
            w=bs[i:j];allw.add(w)
            if any(i<=x<j for x in M):good.add(w)
    return good==allw,len(allw)
c=[0,0]
for _ in range(6000):
    T=words(rng)[:rng.randrange(1,36)];n=len(T)
    M=sorted(rng.sample(range(n),rng.randrange(1,min(n,9)+1)))
    a=is_attractor(T,M)[0];b=brute(T,M)[0];assert a==b,(T,M);c[a]+=1
    k=max(len({bytes(T[i:i+k]) for i in range(n-k+1)})/k for k in range(1,n+1));assert abs(k-delta(T))<1e-9
print('checker = definition on 6000 cases, (no,yes)=',c)
# how small can the site set of the family get, greedily?
for r,H in((1,2),(2,1),(3,1)):
    M,a,b,lv=family(r,H,rng);T=lv[H];S=set(range(len(T)))
    S={x for x in S if x<400} if len(T)<2000 else S
    print(r,H,'one site only',is_attractor(T,{4})[0],'every 7th letter',is_attractor(T,range(0,len(T),7))[0])
