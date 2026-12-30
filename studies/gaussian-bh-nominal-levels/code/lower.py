"""Finite lower bounds by conditional Gaussian integration, using integers only."""
from math import isqrt, comb
from normal import S, P, J, STEP, up, q_interval as Q, critical

# m, tails, reciprocal q, number of alternatives, 100*loading, 1000*mean
CASES = (
 (1000,1,20,25,28,4061), (1000,1,10,25,23,3544),
 (1000,2,20,14,30,4621), (1000,2,10,8,23,4420),
 (10000,1,20,350,28,3969), (10000,1,10,200,20,3627),
 (10000,2,20,140,30,4638), (10000,2,10,100,25,4388),
 (100000,1,20,2500,25,4073), (100000,1,10,2000,20,3628),
 (100000,2,20,1400,28,4639), (100000,2,10,1000,25,4540),
 (1000000,1,20,25000,25,4073), (1000000,1,10,20000,20,3628),
 (1000000,2,20,14000,28,4790), (1000000,2,10,14000,25,4445),
)


def rank_grid(m, b):
    kset = set(range(1, 17))
    for start in (16, b+1):
        k = start
        while k < m:
            kset.add(k)
            k += max(1, k//4)
    kset.update({m, b+1, (b+1)*102//100, (b+1)*107//100, (b+1)*115//100})
    return sorted(k for k in kset if k <= m)


def survival(base, k):
    v = P
    while k:
        if k & 1:
            v = up(v*base, P)
        k //= 2
        if k:
            base = up(base*base, P)
    return v


def atom(N, d, p_hi, p_next_lo):
    if d < 0 or d > N:
        return 0
    return min(P, up(comb(N,d)*p_hi**d * survival(P-p_next_lo, N-d), P**d))


def binomial_tail(N, d, p_hi):
    if d <= 0:
        return P
    if d > N:
        return 0
    a = N*p_hi
    if d*P <= a:
        return P
    diff = d*P-a
    out = up(a*P**2, a*P+diff**2)
    s = min(8, d, max(1, up(d*P-a, P)))
    f = 1
    for j in range(s):
        f *= d-j
    return min(out, up(a**s, f*P**(s-1)))


def integrate(row, step_milli=2):
    m, c, recip, b, loading, mu0 = row
    n = m-b
    N = n-1
    mu = mu0*(S//1000)
    rho = loading*(S//100)
    sigma = isqrt(S*S-rho*rho)
    grid = rank_grid(m,b)
    crit = [critical(k, recip*m*c) for k in grid]
    i0 = grid.index(b+1)
    assert (mu-5*S > -crit[-1][0]) or c == 1
    # For two tails no negative alternative can pass on [-5,5].
    total = 0
    for y in range(-5*J, 5*J, step_milli):
        yl = y*STEP
        yr = min(5*J, y+step_milli)*STEP
        mass = max(0, Q(yl)[0]-Q(yr)[1])
        if not mass:
            continue
        lo = i0 if mu-yr >= crit[i0][1] else 0
        left = rho*yl
        right = rho*yr
        lo_prob = []
        hi_prob = []
        lower = []
        current = P*recip*m
        for idx,(k,(x0,x1)) in enumerate(zip(grid,crit)):
            if idx < lo:
                lo_prob.append(0)
                hi_prob.append(0)
                lower.append(current)
                continue
            a = x1*S - left
            z = x0*S - right
            p = Q(up(a,sigma+(a < 0)))[0]
            u = Q(z//(sigma+(z >= 0)))[1]
            if c == 2:
                a = x1*S + right
                z = x0*S + left
                p += Q(up(a,sigma+(a < 0)))[0]
                u += Q(z//(sigma+(z >= 0)))[1]
            assert 0 <= p <= u
            lo_prob.append(p)
            hi_prob.append(min(P,u))
            current = min(current, (p*m*recip)//k)
            lower.append(current)
        # Allocate probability to the lowest bounds first.
        rem = P
        bound = 0
        for i in range(len(grid)-1,lo,-1):
            if lower[i] == lower[lo]:
                break
            k = grid[i]
            h = grid[i-1]+1
            x0, x1 = crit[i]
            may = mu-yl >= x0
            must = mu-yr >= x1
            if k <= 15:
                assert k == h and grid[i+1] == k+1
                hi = 0
                for sh in ((b,) if must else (0,b) if may else (0,)):
                    hi = max(hi, atom(N,k-1-sh,hi_prob[i],lo_prob[i+1]))
            else:
                hi = binomial_tail(N, h-1-b*may, hi_prob[i])
            take = min(hi,rem)
            bound += take*lower[i]
            rem -= take
            if not rem:
                break
        bound += rem*lower[lo]
        total += bound*mass
    return (total*n)//(m*P**2)


if __name__ == "__main__":
    import sys
    for j, row in enumerate(CASES):
        if sys.argv[1:] and str(j) not in sys.argv[1:]:
            continue
        estimate = integrate(row, 1 if row[0]==1000 else 3)
        print(j, row, estimate*10**7//P, flush=True)
