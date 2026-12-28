# hill climbing: change lengths, arcs and parameters to push one quotient of Appendix B as high as possible
import random,simulate as C,sys,time
names=['expired, some alive <= E','expired, all dead <= Nh/(gb)','internal pieces <= 2E','bridge events <= E+S','tickets <= E','retained activations <= 2(b+1)(D+N)','kZ <= (2b+4)(D+N)','loose <= 4g(D+N)+gL']
def val(I,which):
    n,w,E,par,src,sd=I
    S=C.Sim(n,dict(w),set(),src,rnd=random.Random(sd),**par); S.run(); q=C.ineq(S.c,n,len(E),par['g'],par['k'],par['b'])
    for a,(x,y) in q.items():
        if x>y: print('VIOLATED',a,x,y,I); sys.exit(1)
    x,y=q[which]; return x/y,x,y
def fresh(r):
    n=r.choice((30,60,120)); w,E=C.gen(r,n,r.randint(0,n//2),r.choice((1,3,20)),r.choice((0,.3)))
    return [n,w,E,dict(g=2,k=r.choice((2,3)),b=1,F=r.choice((2,3)),I0=r.choice((1,2,4)),S0=r.choice((2,4,8,16)),lim=3),r.randrange(n),r.randrange(10**6)]
def mutate(I,r):
    n,w,E,par,src,sd=I; w=dict(w); par=dict(par)
    for _ in range(r.choice((1,1,2,5))):
        u,v=r.choice(sorted(E)); a=(u,v) if r.random()<.5 else (v,u); z=r.random()
        if z<.15 and (a[1],a[0]) in w: w.pop(a,None)
        else: w[a]=r.choice((0,0,1,2,3,5,8,20,50))
    z=r.random()
    if z<.08: par['S0']=r.choice((1,2,4,8,16,32))
    elif z<.14: par['I0']=r.choice((1,2,3,4,8))
    elif z<.18: par['F']=r.choice((2,3,4))
    elif z<.2: src=r.randrange(n)
    elif z<.25: sd=r.randrange(10**6)
    return [n,w,E,par,src,sd]
T=float(sys.argv[1]); runs=0
for i in map(int,sys.argv[2].split(',')):
    r=random.Random(100+i); t0=time.time(); best=max(((val(I,names[i]),I) for I in (fresh(r) for _ in range(150))),key=lambda t:t[0]); start=best[0][0]; last=time.time()
    while time.time()-t0<T:
        J=mutate(best[1],r); q=val(J,names[i]); runs+=1
        if q[0]>=best[0][0]: best=(q,J)
    (q,x,y),I=best; print(f'{names[i]:40s} start {start:.3f} best {q:.3f} ({x} of {y:.0f}) n={I[0]} {I[3]}',flush=True)
print(runs,'runs, no violation')
