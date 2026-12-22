from core import *

def kkt():
 d=Q('0.00013')
 assert min(r0)-d>Q('.16') and min(mu0)>Q('.56')
 for i,u,b in product(range(7),range(2),range(2)):
    if (i,u,b) not in walls:assert abs(xy(i)[u]-b)-r0[i]>2*d
 for i,j in edges:
    if (i,j) not in active:assert dist2(i,j)>(r0[i]+r0[j]+5*d)**2
 assert max(sum(i in e for e in active) for i in range(7))<=6
 F,J=system(z0,mu0)
 assert max(map(abs,F))<Q('1e-14')
 A=[row[21:] for row in J[:21]];H=[row[:21] for row in J[:21]]
 L=mul(inv(mul(tr(A),A)),tr(A))
 assert inf(L)<9 and mul(L,A)==unit(20) and inf(mul(L,H))<160
 assert 2*Q('.16')**(-3)<500
 assert 108*d<1 and (9*Q('1e-14')+160*d+9*250*d*d)/(1-108*d)<165*d<Q('.56')
 V=inv(J)
 for r,t,b in [(V[:21],0,Q('0.95')),(V[:21],21,20),(V[21:],0,16),(V[21:],21,341)]:
    assert inf([v[t:t+21] for v in r])<b
 a=500*d+12*165*d+12*d*165;b=12*d
 assert max(Q('0.95')*a+20*b,(16*a+341*b)/165)<Q('.65')
 assert max(Q('0.95')+20,(Q(16)+341)/165)<27
 return V

def symmetry():
 for p,swap,rev in [([2,5,0,3,6,1,4],True,False),([6,5,4,3,2,1,0],False,True)]:
    for i,j in enumerate(p):
        for u,x in enumerate(xy(i)):
            y=xy(j)[1-u if swap else u]
            assert abs(x-(1-y if rev else y))<Q('1e-14')
        assert abs(r0[i]-r0[j])<Q('1e-14')

def polynomial(t):
    A=(t*t-1)**2+4*t
    B=2*t**3+t*t-1
    assert A>0 and B>0
    return 2*B**2-A**2

def digits(count):
    # Positive root in 1.14..1.15. All bisection comparisons are exact.
    x=Q(114,100);y=Q(115,100);d=Q('0.00013')
    assert x*x<(r0[1]-d)/(r0[0]+d) and y*y>(r0[1]+d)/(r0[0]-d)
    assert polynomial(x)<0<polynomial(y)
    assert -4*y**3+6*Q('1.41')*x*x+2*(2+Q('1.41'))*x-4>0
    S=10**(count+12)
    l=int(x*S);h=int(y*S)
    while h-l>1:
        t=(l+h)//2
        A=(t*t-S*S)**2+4*t*S**3; B=S*(2*t**3+t*t*S-S**3)
        if 2*B*B<A*A:l=t
        else:h=t
    l,h=Q(l,S),Q(h,S)
    assert polynomial(l)<=0<=polynomial(h)
    r=Q(isqrt(2*S*S),S);s=r+Q(1,S)
    assert r*r<2<s*s
    a=1/(h*h+2*h+1+s);b=1/(l*l+2*l+1+r)
    c=l*l*a;e=h*h*b
    u=r/2-(1+s)*e;v=s/2-(1+r)*c
    answers=[]
    for low,high in [(l,h),(a,b),(c,e),(u,v),(a**4*c**2*u,b**4*e**2*v)]:
        assert low>0 and int(low*10**count)==int(high*10**count)
        answers.append(str(int(low*10**count)).zfill(count+1))
    return [q[0]+'.'+q[1:] for q in answers]

if __name__=='__main__':
    import json
    a=Reader();a.run()
    assert a.worst<Q('0.000006589530815')
    assert a.count==10524 and len(a.close)==18 and len(roots())==694 and a.depth==202
    T=json.loads((home/'inverse.json').read_text())
    assert len(T)==len(a.close)
    err=max(locate(row,t) for row,t in zip(a.close,T))
    assert err<Q('0.000121')
    kkt();symmetry()
    result=digits(1000)
    assert result==(home/'digits.txt').read_text().splitlines()
    print('1000 decimal places checked for t, three radii and product.')
    print(result[-1][:54]+'...')
