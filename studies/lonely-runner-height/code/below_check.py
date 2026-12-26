"""Check the arithmetic and finite alternatives for the two-modulus bound. Python >=3.10."""
from fractions import Fraction as F
from itertools import product
from math import gcd

def verify():
    L=24
    tau=F(3,2000)
    h=F(1,250)
    A=tau/L
    u=F(9,4)
    P=2-A
    assert (F(27,10)**24)*h>5520
    assert (F(27,10)**24)*2>2261078657
    assert 2*(h/4-(4+h)*F(584,10**6)/L)>tau*(1+F(1,L))
    assert P>F(199,100) and P-F(1,4)>F(3,2)
    # Costs over p. d <= N/4 at center p-d.
    assert 2*P-3*F(1,4)>u and P>1
    # Five inverse tests. Check the gcd guards without any residue assumptions on x.
    tests=[(2,4),(12,4),(2,16),(8,16),(12,24)]
    S=[2,4,6,8,12,16,18,24,36]
    for i,j in tests:
        assert P-F(i,36)>1 and P-F(i,36)>F(j,36)
        assert 2*P-F(2*i+j,36)>u
        assert all(i%r==0 for r in [2,3] if j%r==0)
        assert not any(j%t==0 and gcd(t,6)==1 for t in range(2,j+1))
        assert i in S and j in S and i+j in S
        assert (abs(j-i) in S or j-i==14)
    # Low alternatives at 2,4,6 and shifted one at 18.
    assert F(6,36)<=F(1,4)
    # For N/4<d<=N/2, D=p-d, and |sN+v|<D, v=-sd+lD.
    # Strict affine inequalities are tested over the full closed box, including corners.
    poss=set()
    for s,l in product(range(-4,2),range(-3,5)):
        def states():
            for a,d in product([0,A],[F(1,4),F(1,2)]):
                p=2-a;D=p-d;v=-s*d+l*D
                yield v,u-v,D-s-v,D+s+v
        if all((max(w)>=0 if j==1 else max(w)>0) for j,w in enumerate(zip(*states()))):
            poss.add((s,l))
    assert 5-u>2 and P-F(1,2)>1
    assert (P-F(1,2))*4>u+2
    assert poss<={(-1,0),(-2,0),(-1,1),(-2,1)},poss
    # A_j is jx in V, B_j is p-jx in V, C_j is p+jx in V.
    # For each j in S, either no speed or just one of A,B,C occurs. 
    # The B_4 hypothesis fixes state 4. Rule out both extra upper candidates.
    seen=0
    for seq in product('-ABC',repeat=len(S)-1):
        z=dict(zip([i for i in S if i!=4],seq));z[4]='B'
        if any(z[i]!='A' and z[2*i]!='A' for i in (2,4,6,18)):continue
        def passes(i,j):
            return z[i]=='B' or z[j]=='A' or z[i+j]=='B' or (j<i and z[i-j]=='B') or (j>i and z.get(j-i)=='C')
        if all(passes(i,j) for i,j in tests):raise AssertionError(z)
        seen+=1
    assert seen>0
    # Divisor ratios, inclusion-exclusion error, and final comparison.
    assert 3*L>=(4*F(21,10))**2
    assert F(13,100)**2>4*h
    length=F(1,72)-(A+3*h)/8
    assert length>0 and 2+h-8*F(1,72)>F(3,2)
    err=F(13,100)*L/(F(27,10)**12)
    margin=(2*length-F(91,100)*h)*F(21,10)-err-27*tau
    assert margin>F(3,1000)
    print('p-4x: checked',4**8,'states,',seen,'satisfy the low conditions')
    print('shifted alternatives',sorted(poss))
    print('margin in N/log(N) units exceeds 3/1000:',margin)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python with assertions.')
    verify()
