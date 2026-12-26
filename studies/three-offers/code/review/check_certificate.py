# Second review of the three-offer theorem; written from the definitions, shares no code with the author's files.
import sys,time
from sympy import symbols,Poly,together,fraction,cancel,Rational,expand
import random
from fractions import Fraction as Fr
t0=time.time()
a,b,c,d,X,J,K=symbols('a b c d X J K',nonnegative=True)
R,q1,w1,U=symbols('R q1 w1 U',positive=True)
T=X+J+K;x=X/T;y=(X+J)/T;q=q1/R;w=w1/R;Q=R+q1;p=U/Q
r=p+q+w*(y+p);A=1/(1+w);B=1/(1+q);H=(x+q)/(x+q+w*(y+p));Kk=1/(1+p)
G=r+x-3*(1+y)+4*(B*Kk*(1-y+x)+(B+A*Kk)*(y-x)+A*H*x)
Ds=Q*(R*X+q1*T)+w1*(Q*(X+J)+U*T)
N=expand(cancel(together(G*R*Q*(Q+U)*(R+w1)*T*Ds)));print('N is a polynomial:',N.is_polynomial(X,J,K,R,q1,w1,U),'terms',len(N.args),round(time.time()-t0),'s',flush=True)
P=Poly(N,X,J,K);assert all(sum(m)==2 for m in P.monoms())
co=lambda *m:P.coeff_monomial(X**m[0]*J**m[1]*K**m[2])
C=dict(A=co(2,0,0),B=co(1,1,0),C=co(0,2,0),D=co(1,0,1),E=co(0,0,2),F=co(0,1,1))
cones=[(a,a+b,a+b+c,d),(a+b+c,a,a+b+c+d,b),(a+b,a,a+b+c,b+d),(a+b+c+d,a,a+b,c),(a+b+c+d,a,a+b+d,b+c),(a+b+c+d,a,a+b,b+c+2*d),(a+b+c,a,a+b,b+2*c+d)]
g=(a,b,c,d);ok=True
for i,s in enumerate(cones,1):
    S=dict(zip((R,q1,w1,U),s));V={k:Poly(expand(v.subs(S,simultaneous=True)),*g) for k,v in C.items()}
    neg=lambda f:Poly({m:-v for m,v in f.terms() if v<0} or {(0,0,0,0):0},*g)
    be,de=neg(V['B']),neg(V['D']);L=[V['A'],V['C'],V['E'],V['F'],4*V['A']*V['C']-be**2,4*V['A']*V['E']-de**2,4*V['A']*V['F']-2*be*de]
    good=all(v>=0 for f in L for v in f.coeffs());ok&=good;print('cone',i,good,[len(f.terms()) for f in L],flush=True)
print('certificate',ok,round(time.time()-t0),'s')
# do the cones cover {q1<=w1}? exact random points
def cover(R,q,w,U):
    n=0
    for f in (lambda:(R,q-R,w-q,U),lambda:(q,U,R-q-U,w-R),lambda:(q,R-q,w-R,U-(R-q)),lambda:(q,w-q,U,R-w-U),lambda:(q,U-(R-w),R-w,w-q-(U-(R-w))),lambda:(q,w-q,(R-w)-(U-(R-q)),U-(R-q)),lambda:(q,w-q,R-w,U-(R-q)-(R-w))):
        n+=min(f())>=0
    return n
rnd=random.Random(3);m=9
for _ in range(60000):
    q=rnd.randint(0,12);w=q+rnd.randint(0,12);m=min(m,cover(rnd.randint(1,24),q,w,rnd.randint(0,40)))
print('min number of cones containing a random point',m)
