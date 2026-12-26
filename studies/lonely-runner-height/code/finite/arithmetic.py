"""Exact arithmetic for the two intermediate ranges. Python >= 3.10."""
from fractions import Fraction as F
from math import prod,lcm,factorial
from itertools import combinations
from proofs import base,prime
def run():
    # Rational enclosures for e and exp(27).
    lower=sum(F(1,factorial(j))for j in range(13))
    upper=lower+F(14,13*factorial(13))
    assert 5*10**11<lower**27<upper**27<54*10**10
    N0=20000000
    a=F("2.0002")/F("2.00005")
    h=F(".000276")
    assert a*54*10**10+1<6*10**11
    assert F("2.000125")*(a+F(1,N0))<2+h
    assert N0*h==5520
    def tail(start):
        product=prod(1+F(1,q*(q-1))for q in range(start,101)if prime(q))
        return product*F(100,99)
    assert tail(3)<F("1.33")
    assert 5520<2**13 and 5520<lower**9
    assert F("1.33")*(F(2,3)+F(7*10,5520))<F(".91")
    x=(1-h)/96
    for A,M in [(F(10,13),6),(F(2,3),10)]:
        assert max(sum(A*j<k<=j for k in base) for j in base)<=M
    assert F(10,13)*x>=h and 8*x<F(1,2)
    slack=8*F(3,13)*x-4*h-72*F(".91")*h
    assert slack>0
    print('Middle range, normalized slack',slack)
    h=F(".00065")
    assert 4*F(".000584")*(4+2*h)<F(".00935")
    assert h-F(".00935")/27>F(".00030")
    x=(1-h)/96
    assert 2*x/3>h and 8*x<F(1,2)
    N1=5*10**11
    assert N1>2261078657 and N1<2**39
    assert 4*h*40**2<N1*F(".000003")**2
    assert h*N1>10**8
    assert tail(7)<F("1.10")
    assert 10**8<4**14 and 10**8<lower**19
    assert 45*15*F("1.1")*20<10**8*F(".001")
    eta=F(".102")
    def S(t):
        groups=((F(1),8),(F(5,4),2),(F(3,2),4),(F(15,8),1))
        return sum(b*(t if t<=(1+eta)*w else eta*w*t/(t-w))for w,b in groups)/15
    L=8*x/3-3*h-F(".000003")
    for t in (F(2),F(1653,800)):
        assert F(2,3)*F("1.001")*S(t)<F(".31")
    assert L>120*F(".31")*h
    subsets=[(*low,j) for j in base for low in combinations([k for k in base if 2*j<3*k and k<j],4)]
    C=sum(F(3*min(I)-2*max(I),3*lcm(*I)) for I in subsets)
    assert len(subsets)==678 and C==F(306612533,44790183900)
    assert 12*678*4<N1*F(".000001")
    B=[F(1),F(551,500),F(551,400),F(1653,1000),F(2)]
    slack=min(L-32*F("1.001")*S(t)*h-24*t*C*x-F(".000001") for t in B)
    assert slack>F(".0009")
    print('Large range, five-element subsets',len(subsets),'sum',C,'least normalized slack',slack)
if __name__=='__main__':run()
