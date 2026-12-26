"""Exact certificate for the two-depth lower bound. Python 3.10+, no packages.

The exhaustive check of bins does not assume the five residual cutoffs of
the proof. It uses physical size lower bounds and a dynamic program on the
common load. The separate offline check uses physical upper bounds.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
from decimal import Decimal,localcontext

eps=F(1,10**12)
u=F(1,12642)-10*eps
v=(1+28*eps)/301
w=(1+28*eps)/49
alo=(1+eps)/7
ahi=(1+2*eps)/7
heavy1=F(1,2)+eps
medium2=(1+eps)/3
heavy2=(1+eps)/2
def medium3(gamma):return (5-2*eps-3*gamma)/14
def heavy3(gamma):return (7+gamma)/14
scale=25284
t=F(15427845,10**7)
par=3-5*t/4
def poly(r):return 60*r*r-(1363-F(7,2537))*r+1960
def old(r):return 60*r*r-1363*r+1960

def offline():
    assert 0<u<v<w<alo<ahi<F(1,6)
    assert F(1,12643)<u<F(1,12642)
    assert 294*(u+v)<1 and 42*(u+v+w)<1
    assert scale%12642==scale%294==scale%42==0
    assert (scale//7)%12==scale%12==0
    for group in (7*(u+v),u+v+w):
        assert group<F(1,42)-9*eps
        assert 6*(ahi+group)<1
        assert heavy1+3*(ahi+group)<1
        assert heavy2+medium2+ahi+group<1
        for g in (0*eps,eps/5):
            m=medium3(g);h=heavy3(g)
            assert F(1,3)<m<h<=1
            assert h+3*(ahi+group)<1
            assert h+m+(1+eps+g)/7==1
            assert h+m+6*group<1
            assert 2*m+(1+eps+5*g)/7+alo==1+2*g/7
    # M=12*k and a'=12*q. Check the coefficients of k-q and q.
    for q,d in [(0,1),(1,0)]:
        M=12*(q+d);marked=12*q
        m=7*(M-marked)//6;h=(7*M-5*marked)//6
        x,y,z=marked//3,M-marked,(M-marked)//6
        assert h%2==0 and x+y+z==h
        assert 3*x+y==M and 3*x+6*z==M and y+z==m
    assert max((12-(a%12))%12 for a in range(12))==11
    print('PASS both paths, all offline group types, integer count identities')

def separation():
    # Small sample of complete binary trees. The proof uses the invariant
    # that a median leaves 2^j-1 candidates on either side, for every j.
    for M in range(1,11):
        for choices in product([False,True],repeat=M):
            left,right=1,2**(M+1)-1
            exponents=[]
            for opener in choices:
                mid=(left+right)//2
                exponents.append(mid)
                if opener:left=mid+1
                else:right=mid-1
            assert left==right
            for d,opener in zip(exponents,choices):
                assert (d<left if opener else d>left)
    print('PASS sample median decisions, all 2046 binary histories of lengths 1 to 10')

def online():
    # A pre-existing bin can take new A items and then has three separate
    # continuations. All tail items have weight one before path weighting.
    # For a medium followed by a heavy, two media are the lightest pair.
    d=medium3(eps/5)
    assert min(d,medium2)>F(1,3)
    assert heavy1>F(1,2) and heavy2>F(1,2) and min(heavy3(0),heavy3(eps/5))>=F(1,2)
    L=lcm(*(s.denominator for s in (u,v,w,alo,heavy1,medium2,d)))
    U,V,W,A,H,B,D=[int(L*s) for s in (u,v,w,alo,heavy1,medium2,d)]
    assert V>42*U
    def envelope(load):
        # Test every extra A count. Independent physical lower bounds on
        # the three future sizes give an upper bound on the possible counts.
        return max(i+(rem//H)+(rem//B)+(rem//D)
                   for i in range(7) if (rem:=L-load-i*A)>=0)
    Umax=L//U
    assert Umax==12642 and L//V==300 and L//W==48
    # For at least one U, replace every V by 42 U for the load bound.
    # In units 1/42 this preserves the weight. Enumerate every total.
    before=[envelope(j*U) for j in range(Umax+1)]
    after=[0]*(Umax+1)
    for j in range(Umax,-1,-1):
        after[j]=42*before[j]
        # W is at least 258 U in size and has weight 6. Relax to 258 U.
        if j+258<=Umax:after[j]=max(after[j],6+after[j+258])
    assert W>258*U
    maxu=max(F(j,42)+before[j]+after[j] for j in range(1,Umax+1))
    assert maxu==301
    # No U. Enumerate actual V counts and actual W counts separately.
    maxv=maxw=-1;count=0
    for j in range(301):
        early=envelope(j*V)
        for k in range((L-j*V)//W+1):
            if not (j+k):continue
            late=envelope(j*V+k*W)
            if j:
                maxv=max(maxv,j+early+6*k+42*late)
            else:maxw=max(maxw,6*k+42*late)
            count+=1
    assert maxv==300 and maxw==288
    # A-opening bins have at least one separated opener. The sole case
    # in which the separation is needed is i=2 in the third branch.
    amax=-1
    for i in range(1,7):
        rem=L-i*A
        three=rem//D
        if i==2:three=min(three,1)
        amax=max(amax,i-1+rem//H+rem//B+three)
    assert amax==5
    print('PASS',Umax,'relaxed common loads and',count,'V,W pairs')
    print('caps at U,V,W and A (beyond the opener):',maxu,maxv,maxw,amax)

def inequality():
    assert old(t)<0<poly(t)
    assert F('1.54')<t<F('1.55') and 120*F('1.55')<1363-F(7,2537)
    assert poly(F('1.542784520462848'))>0>poly(F('1.542784520462849'))
    # Recompute all stop multipliers and weighted totals without assuming
    # a relation between the two opener counts. Check as a polynomial of
    # degree <=2 in t and affine in each count and its rounding error.
    for r in [F(0),F(1),F(2),t]:
        aweight=3-5*r/4
        cU=1;cV=300-288-(aweight+5);cW=288-42*(aweight+5)
        if r==t:assert min(cU,cV,cW,aweight)>0
        assert cU+cV+cW+43*(aweight+5)==301
        for a,b,da,db in product((0,1),repeat=4):
            N=scale;norm=F(295,7)*N
            val=F(N,42)+N+6*N
            cost=F(cU*N,12642)+cV*N/294+cW*N/42
            for M,coef,count,inc in [(N//7,1,a,da),(N,42,b,db)]:
                marked=count+inc
                n3=F(7*(M-marked),6)
                h3=F(7*M-5*marked,6)
                val+=coef*(M+(aweight-1)*count+F(M,3)+M+M+n3+h3)
                cost+=coef*(aweight*M/6+F(M,3)+F(M,2)+M+h3/2+h3)
            assert val-r*cost==norm*poly(r)/336-(aweight-1)*(da+42*db)
    assert F(295,7)*poly(t)/336 == F(12229574971,4045440000000000) > F(302,10**8)
    assert 473*(par-1)<34
    print('old and new polynomials at',t,':',old(t),poly(t))
    print('PASS 15 stop coefficients, arbitrary opening statistics, both rounding terms')
    print('gain per N at rational witness',F(295,7)*poly(t)/336,'rounding loss at most',473*(par-1))
    with localcontext() as ctx:
        ctx.prec=42
        def root(a):return (a-(a*a-Decimal(4*60*1960)).sqrt())/120
        c=root(Decimal(1363)-Decimal(7)/2537)
        print('lower bound',c,'difference',c-root(Decimal(1363)))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    offline();separation();online();inequality()

