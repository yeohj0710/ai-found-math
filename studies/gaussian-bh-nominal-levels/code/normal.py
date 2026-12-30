"""Directed rational enclosures for standard normal probabilities and quantiles."""
from math import isqrt, factorial
from functools import lru_cache

S = 10**8               # argument scale
P = 10**26              # probability scale
W = 10**74              # working scale for the alternating series
J = 1000                # grid points per unit
STEP = S // J
assert S % J == 0


def up(a, b):
    assert b > 0
    return -((-a)//b)


def atan_bounds(m):
    lo = hi = 0
    for j in range(71):
        d = (2*j+1) * m**(2*j+1)
        n = W if j%2 == 0 else -W
        lo += n//d
        hi += up(n, d)
    return lo-1, hi+1


def leading_constant():
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pi_low, pi_high = 16*a-4*d, 16*b-4*c
    low = isqrt(W**3 // (2*pi_high))
    high = 1+isqrt(W**3 // (2*pi_low))
    assert high-low < 10000
    return low


C0 = leading_constant()
assert 100 * 41**221 * P < factorial(221)


def direct(j):
    """For 0 <= j/S <= 9, both integers below have error at most 2/P."""
    assert 0 <= j <= 9*S
    a = j*j
    b = 2*S*S
    term = W
    val = integ = 0
    for k in range(221):
        sign = 1 if not (k & 1) else -1
        val += sign*term
        integ += sign*(term//(2*k+1))
        term = term*a // (b*(k+1))
        if term == 0:
            break
    q = P//2 - (C0*j*integ*P)//(S*W*W)
    density = C0*val*P//(W*W)
    return q, density


@lru_cache(maxsize=1)
def table():
    return [direct(i*STEP) for i in range(9*J+1)]


def q_interval(x):
    """Return lower and upper bounds for P times Q(x/S)."""
    if x < 0:
        a, b = q_interval(-x)
        return P-b, P-a
    if x >= 9*S:
        return 0, table()[-1][0]+2
    i, r = divmod(x, STEP)
    (q, density), (q2, _) = table()[i], table()[i+1]
    v = q + ((q2-q)*r)//STEP
    curvature = up((i+1)*(density+2), 8*J**3) if r else 0
    return max(0, v-2-curvature), min(P, v+3)


@lru_cache(maxsize=None)
def critical(k, denominator):
    """Return adjacent grid bounds on S times Q inverse(k/denominator)."""
    assert 0 < 2*k < denominator and k*10**12 > denominator
    lo, hi = 0, 9*S
    while hi-lo > 1:
        j = (lo+hi)//2
        q, _ = direct(j)
        if (q-2)*denominator > k*P:
            lo = j
        elif (q+2)*denominator < k*P:
            hi = j
        else:
            raise ArithmeticError("increase working precision")
    return lo, hi
