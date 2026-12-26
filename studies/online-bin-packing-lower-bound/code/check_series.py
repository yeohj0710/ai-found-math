"""Exact supporting checks for branching before the adaptive stage.

The proof works for every fixed depth. Here we instantiate depths 1 to 7
and also bound the infinite remainder by a rational geometric series.
No third-party library is used. Run Python 3.10 or newer without -O.
"""
from fractions import Fraction as F
from math import prod
from decimal import Decimal, localcontext

old_coefficient = F(1363)
lo, hi = F('1.54'), F('1.55')
witness = F('1.5427845')


def poly(t, c):
    return 60*t*t-c*t+1960


def root(c):
    # Only for display. All comparisons use the polynomial on rationals.
    with localcontext() as ctx:
        ctx.prec = 60
        x = Decimal(c.numerator)/Decimal(c.denominator)
        return (x-(x*x-4*60*1960).sqrt())/120


def scales(n):
    a = [6]
    for _ in range(n):
        a.append(a[-1]*(1+a[-1]))
    return a


def tail_bound(n):
    a = scales(n+1)
    e = [F(1)]
    for u in a[:-1]:
        e.append(e[-1]/u)
    numerator = sum(e[j]/(a[j]+1) for j in range(n))
    denom = sum(e[:n+1])
    assert numerator/denom < F(1, 7)
    assert a[n]*e[n+1] == e[n]
    assert e[n]/(a[n]+1) > numerator/denom*e[n+1]
    # The ratio increases. In the numerator, the first omitted term
    # is below e[n+1], and every next majorant shrinks at least sixfold.
    low = 8*numerator/denom
    high = 8*(numerator+F(6, 5)*e[n+1])/denom
    return 1364-high, 1364-low


def terminal_checks(eps, bundle):
    A = (1+2*eps)/7
    assert 6*(bundle+A) < 1
    assert 3*(bundle+A)+(1+2*eps)/2 < 1
    assert bundle+A+(1+eps)/3+(1+eps)/2 < 1
    # Each expression is affine in gamma. A strict exclusion using
    # 2*gamma/7 additionally relies on gamma > 0 in the actual input.
    for g in (0*eps, eps/5):
        D = (5-2*eps-3*g)/14
        H = (7+g)/14
        assert F(1, 3) < D < H <= 1
        assert H+3*(bundle+A) < 1
        assert H+D+6*bundle < 1
        assert H+D+(1+eps+g)/7 == 1
        assert 2*D+(1+eps+5*g)/7+(1+eps)/7 == 1+2*g/7
        assert 0 < 2*(F(5, 14)-D) < eps
    # Count the future items for A-opened bins with a separated opener.
    m1, m2, m3 = (1+2*eps)/2, (1+eps)/3, (5-2*eps-3*eps/5)/14
    counts = []
    for i in range(1, 7):
        residual = 1-i*(1+eps)/7
        c = [residual//m1, residual//m2, residual//m3]
        if i == 2:
            c[2] = min(c[2], 1)
        counts.append(c)
        assert sum(c)+i-1 <= 5
    assert list(zip(*counts)) == [(1, 1, 1, 0, 0, 0),
                                   (2, 2, 1, 1, 0, 0),
                                   (2, 1, 1, 1, 0, 0)]


def tree(n):
    a = scales(n)
    B = 7*a[n]
    N = 2*B
    eps = F(1, 100*B*B)  # largest allowed perturbation
    u = F(1, B)-10*eps
    assert 1//u == B and (10*B+1)*eps < F(1, B)
    # Derive the cutoffs as an ordered list of slot requirements.
    slots = sorted([F(1, 2), F(1, 3), F(2, 3), F(5, 14), F(5, 7)])
    cuts = [F(1)] + [1-z for z in slots]
    assert cuts == [1, F(2, 3), F(9, 14), F(1, 2), F(1, 3), F(2, 7)]
    assert all(B % x.denominator == 0 for x in cuts)
    assert [7*x+k == 7 for k, x in enumerate(cuts)] == [
        True, False, False, False, False, True]
    assert all(7*x+k <= 7 for k, x in enumerate(cuts))

    y = [F(1, a[j]+1) for j in range(n)]
    M = [6*N//v for v in a[:-1]]
    d = [prod(a[j:n-1]) for j in range(n)]
    q = [7*d[0]] + d[1:]
    Q = [sum(q[:j+1]) for j in range(n)]
    caps = [7*Q[j]-d[j] for j in range(n)]
    before = F(1, B)
    actual = u
    for j in reversed(range(n)):
        assert 7*before == F(1, a[j+1])
        assert B % (7*y[j].denominator) == 0
        assert N % (7*a[j]) == 0 and M[j] % 12 == 0
        assert M[j]*a[j] == 6*N
        before += y[j]/7
        actual += y[j]*(1+28*eps)/7
        assert before == F(1, 7*a[j]) and actual < before
        bundle = actual*(a[j]//6)
        assert before*(a[j]//6) == F(1, 42)
        assert bundle < F(1, 42)-9*eps
        terminal_checks(eps, bundle)
        assert Q[j]*y[j] == d[j]
        assert 7*Q[j] % d[j] == 0
        for k in range(j+1):
            assert q[k] % d[j] == d[k] % d[j] == 0
        if j:
            assert Q[j-1] == a[j]*d[j]
    L = sum(F(q[j]*M[j], N) for j in range(n))
    assert L == 6*(F(Q[-1], a[n])+sum(d))
    gain = sum(d[j]*y[j] for j in range(n))/(7*L)
    coef = 1364-336*gain
    assert coef == tail_bound(n)[1]
    assert 1362 < coef < 1365 and poly(lo, coef) > 0 > poly(hi, coef)

    # Rebuild the weighted stop sum directly. Use the zero vector and
    # each coordinate vector for actual and rounded opener statistics.
    # Both sums are affine in those counts, of degree <=2 in t after
    # multiplication by t. Evaluation at 0, 1, 2 checks the identity.
    for t in (F(0), F(1), F(2), lo, hi, witness):
        w = 3-5*t/4
        cU = 7*Q[-1]-caps[-1]
        c = [caps[j]-(caps[j-1] if j else 0)-q[j]*(5+w) for j in range(n)]
        assert cU == 1 and c[0] == d[0]*(13-7*w)
        for j in range(1, n):
            assert c[j] == d[j]*(a[j-1]+1-w)
        if lo <= t <= hi:
            assert min(*c, cU, w-1) > 0
        assert cU+sum(c)+(5+w)*sum(q) == 7*Q[-1]
        early = F(cU*N, B)+sum(c[j]*N/(7*a[j]) for j in range(n))
        assert early == L*N*((2-w)/42-gain)
        small = F(7*Q[-1]*N, B)+sum(d)*N
        assert small == L*N/6
        for pos in range(-1, 2*n):
            value, cost, err = small, early, 0
            for j in range(n):
                length = M[j]
                opened = int(pos == j)
                rounded = opened+int(pos == j+n)
                err += q[j]*(rounded-opened)
                m = F(7*(length-rounded), 6)
                h = F(7*length-5*rounded, 6)
                value += q[j]*(length+(w-1)*opened+F(length, 3)+2*length+m+h)
                cost += q[j]*(w*length/6+F(length, 3)+F(length, 2)+length+h/2+h)
            assert value-t*cost == L*N*poly(t, coef)/336-(w-1)*err

    print(f'PASS depth {n}, {7*n+1} stops, root {root(coef):.32f}')
    return coef


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    cs = [tree(n) for n in range(1, 8)]
    assert cs[0] == 1363+F(1, 49)
    assert cs[1] == 1363-F(7, 2537)
    assert cs[2] == 1363-F(2668931, 962717197)
    assert all(x > y for x, y in zip(cs, cs[1:]))
    assert poly(witness, old_coefficient) < 0 < poly(witness, cs[1])
    cmin, cmax = tail_bound(5)
    assert cmin < cs[-1] < cmax
    left = F('1.54278453765467285175924130081106951489683808')
    right = left+F(1, 10**44)
    assert poly(left, cmax) > 0 > poly(right, cmin)
    assert 120*hi < cmin
    print('PASS two-depth strict witness:', witness)
    print('PASS limiting root, strict rational endpoints:', left, right)
    print('gain over the earlier limiting bound:', root(cmax)-root(old_coefficient))


if __name__ == '__main__':
    main()

