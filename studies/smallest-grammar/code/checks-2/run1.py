import sys,random,time;sys.path.insert(0,__file__.rsplit('run1',1)[0] or '.')
from mine import *
seed=int(sys.argv[1]);rng=random.Random(seed);t0=time.time()
tot=defaultdict(int);wr=0;dens=0;loc=[0,0];mut=0;kt=0
while time.time()-t0<50:
    T=words(rng);n=len(T);P=Parts(T,rng,w=4*(1+math.ceil(math.log2(n+1)))+4,extra=8)
    dk=[len({tuple(T[i:i+k]) for i in range(n-k+1)}) for k in range(1,min(n,40)+1)]
    # full decoding, all strides 2..6, normal and forced budgets
    for b in (2,3,4,5,6):
        for lim in (300,3,1):
            r,st=encode(P,b,lim);assert expand(r)==list(T);tot['dec']+=1
            for q in('fail','long','digit','install'):tot[q]+=st[q]
            tot['maxdig']=max(tot['maxdig'],st['maxdig'])
    # density and nesting
    for j in range(len(P.I)):
        for X in(P.P[j],P.I[j]):
            for _ in range(4):
                a=rng.randrange(n);c=rng.randrange(a,n)+1
                m=sum(1 for x in X if x[1]<c and x[2]>a);dens=max(dens,m/(9*(1+(c-a)/float(scale(j)))))
        for X,Y in zip(P.I[j],P.I[j][1:]):assert not(X[0]==Y[0] and X[2]-X[1]<=scale(j))
    # locality: equal fragments
    r=0;names={}
    for j in range(len(P.I)):
        u=math.floor(scale(j))
        for X,mar in((P.P[j],r),(P.I[j],r+u)):
            cuts={x[1] for x in X}|{n};lab={x[1]:x for x in X}
            for _ in range(6):
                L=rng.randrange(1,n+1);L=min(L,2*mar+rng.randrange(1,60));
                if L>n:continue
                a=rng.randrange(n-L+1);f=T[a:a+L]
                occ=[i for i in range(n-L+1) if T[i]==f[0] and T[i:i+L]==f]
                if len(occ)<2:continue
                c=rng.choice(occ)
                for x in range(mar,L-mar+1):
                    assert (a+x in cuts)==(c+x in cuts);loc[0]+=1
                    if a+x in lab and lab[a+x][2]-a<=L-mar:assert lab[a+x][0]==lab[c+x][0];loc[1]+=1
                m2=mar//3
                for x in range(m2,L-m2+1):
                    if (a+x in cuts)!=(c+x in cuts):mut+=1;break
        r+=3*u
print(seed,dict(tot),'density max',round(dens,3),'locality cuts/labels',loc,'mutated margin failures',mut)
