# second review of the lottery theorem: symbolic checks written from the definitions
from sympy import *
import itertools
r,s,v,x,y,z=symbols('r s v x y z',nonnegative=True)
def FN(P):
    M=zeros(3);t=zeros(3,1)
    for k,p in P.items():
        o=[int(c)-1 for c in k];t[o[0]]+=p
        for i in range(3):
            for j in range(i+1,3):M[o[i],o[j]]+=p
    e=ones(3,1);return M.det(),(e.T*M.adjugate()*(e-t))[0]
H=r**3+2*r**2*s+2*r*s**2-3*r*s*v+s**3-s**2*v-s*v**2+v**3
tab=[(('123','132','213'),s*v,r**3+3*r**2*s+2*r**2*v+3*r*s**2+r*s*v+2*r*v**2+s**3+v**3),(('123','132','231'),v*(r+s),H+r*s),(('123','213','312'),v*(r+s),H),(('123','231','312'),r*s+r*v+s*v,r**2+s**2+v**2-r*s-r*v-s*v)]
one={r:1-s-v}
for n,D,E in tab:
    d,N=FN(dict(zip(n,(r,s,v))));print(n,expand((d-D).subs(one))==0,expand((N-2*D-E).subs(one))==0)
# every 3-subset is a renaming of one of the four rows
S=list(map(''.join,itertools.permutations('123')));orb={}
ren=lambda n,g:frozenset(''.join(g[int(c)-1] for c in k) for k in n)
for c in itertools.combinations(S,3):orb.setdefault(next((i for i,(n,_,_) in enumerate(tab) if any(ren(n,g)==frozenset(c) for g in S)),None),[]).append(c)
print({k:len(q) for k,q in orb.items()})
a,b=symbols('a b',positive=True);d,N=FN({'132':a,'231':b,'321':1-a-b})
b0=(1+a-a**2)/(2*(1+a));g=(a**4-6*a**3-a**2+2*a-3)/(4*a*(a-1)*(a+1));R=a**6-2*a**4+8*a**3+10*a**2-3
print('formula (5)',simplify(N/d-g-(1+a)/(a*(1-a))*(b-b0)**2)==0,"g'",simplify(diff(g,a)-R/(4*a**2*(a-1)**2*(a+1)**2))==0)
al=nroots(R,n=30);al=[q for q in al if im(q)==0 and 0<q<1];print('alpha',al,'u*',2/g.subs(a,al[0]).evalf(20))
# original paper, section 5.3: nature of the two stationary points
for nm,P,pt,dirs in(('I',{'132':1-y,'231':z,'321':1-x-z,'312':x+y-1},{x:Rational(1,2),y:3-sqrt(6),z:sqrt(6)-2},[(1,1,1),(1,0,0)]),('II',{'132':x,'231':x+y+z-1,'321':1-x-z,'213':1-x-y},{x:Rational(1,3),y:Rational(1,3),z:Rational(1,3)},[(1,1,0),(1,0,0)])):
    d,N=FN(P);F=N/d;V=(x,y,z);f=symbols('f')
    print('case',nm,'shares',[simplify(p.subs(pt)) for p in P.values()],'F',nsimplify(simplify(F.subs(pt))),'grad',[simplify(diff(F,q).subs(pt)) for q in V],'second derivs of F',[N_.evalf(6) if (N_:=simplify(sum(e1*e2*diff(F,p,q) for p,e1 in zip(V,dr) for q,e2 in zip(V,dr)).subs(pt))) is not None else 0 for dr in dirs])
