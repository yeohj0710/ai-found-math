"""Rational margins for the free modulus and parity assertions. Run audit_height as well."""
from audit_height import R,J,Q,exp_bounds,weighted_max
def run():
    H=R(".00087");delta=R(".00086");X=R(7,1536);eps=R(12,10**8)
    assert H-delta>(2+delta)/(25*100**2)
    assert 40*16*Q*(2**60+2**72)/eps<exp_bounds(100)[0]
    assert 4*16*Q*exp_bounds(R('3.56'))[1]/eps<exp_bounds(90)[0]
    assert H<X/2 and H<16*X/16 and 16*X<1 and 1+H/2+2*X<R("1.02")
    err=R(14*501,2**24*16)
    B=R(40373844486114757,196199055360000000);V=R(3728555780665721,6131220480000000)
    I=[R('.195'),R('.189')]
    assert 1000*2*100/(16*X*exp_bounds(50)[0])<R(1,10**8)
    assert H/(4*3*15015)>R(1,10**9)
    for i,z in enumerate((R(1,4),1)):
        assert B-(z*H*V+24*eps+24*R('1.02')*err)/(16*X)-R(1,10**8)>I[i]
    C,Z=weighted_max(I,R(1,55))
    assert C==Z==R(2240,429) and R('1.000001')*C*H<X
    print('Parity bound, normalized ratio without count rounding',C*H/X)
    # Prime gap: all quantities below are divided by N, root scale is now y=2x.
    Y=X*2;H=R(96,10**6);L=500;t=R(2,10**6)
    assert H/8-(3*t/8+(4+H+3*t/L)/840)/L>t*(L+1)/L
    assert 2*Y/3*42>R(1,4)
    assert max(sum(2*j<3*k and k<=j for k in J)for j in J)==9
    budget=lambda h,alpha,loss,T: 8*(1-alpha)*Y-4*h-24*(max(sum(alpha*j<k<=j for k in J)for j in J)*(R('.91')*h+R('1.02')*loss)+42*T)
    S=budget(H,R(2,3),0,2*t)
    assert S>R(1,1000)
    print('Prime band slack',S)
    H=R(9,10**5);t=R(1,10**8);B=R(1,10**5)
    S=budget(H,R(2,3),B,2*t)
    assert S>R(3,1000)
    print('One-sided band slack',S)
    # Elementary sieve in an odd class modulo 16.
    L=1000
    assert exp_bounds(20)[1]<10**9<exp_bounds(21)[0]
    assert 4*10**9*L*L<exp_bounds(36)[0]
    assert 37<exp_bounds(R('3.62'))[0]
    assert (4*R('5.03')+2)*36<R('.82')*L
    assert R('.12')*exp_bounds(R('2.1'))[1]<1
    assert R('.12')/22-R('.00001')-R('.00011')>R('.005')
    assert 2*L*16*10**5/(H-3*t)<exp_bounds(90)[0]**2
    assert 16*L*3*(2*L)**2*10**10/(H-3*t)<exp_bounds(100)[0]**10
    assert R('.005')*(H-3*t)/16>2*t
    print('Selection of rough free moduli PASS')
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run Python without optimization.")
    run()
