"""Finite upper bounds. NumPy is used only for int64 arrays and indexing."""
from normal import J, P, table, up
from math import factorial
from functools import lru_cache
import numpy as np

K = 10**6
R = 200
DXY = 25
DEN = 1000
C = 1116 * (K//1000)
assert J == 1000 and (K % J == 0)
assert (8*J) % DXY == 0


def log_check(v, u, n, d):
    # Prove log(n/d) <= v/u by a lower Taylor sum for exp(v/u).
    m = 18
    a = sum(v**i * u**(m-i) * (factorial(m)//factorial(i)) for i in range(m+1))
    assert d*a >= n*(u**m)*factorial(m)


def exp_upper(v):
    # K times exp(-v/DEN), rounded up via (1 + v/(4096 DEN))^-4096
    a = 10**22
    h = up(a*4096*DEN,4096*DEN+v)
    for j in range(12):
        h = up(h*h,a)
    return up(h*K,a)


@lru_cache(maxsize=1)
def exp_lookup():
    return np.array([exp_upper(v) for v in range(16*DEN+1)],dtype=np.int64)


def validate():
    log_check(C,5*K,5,4)
    log_check(2303,1000,10,1)
    log_check(1610,1000,5,1)
    assert table()[J][0]-2 > P//8
    assert (table()[6*J][0]+2)*40000000 < P
    assert (table()[9*J][1]+2)*10**17 < P


def ceil_prod(a,b):
    return (a*b+K-1)//K


def integrate(c, recip, m):
    assert c in (1,2) and recip in (10,20) and 1 <= m <= 10**6
    b_inv = recip*c
    t_inv = b_inv*m
    logs = 2303 if recip == 20 else 1610
    # For each admissible cell retain x_low, y_low, weight, h(y_high),
    # and the amount that can be subtracted from the negative score.
    entries = []
    base = 0
    grid = table()
    for x in range(J,9*J,DXY):
        xl = grid[x][0]+2
        xr = grid[x+DXY][0]-2
        if 4*xr*b_inv > 5*P:
            continue
        w = min(C-min(K,(xr*b_inv*K)//P), up(xl*t_inv*K,P))
        assert 0 <= w <= C
        blo = 32*K//100 if c==1 else 6*x*(K//J)//100
        bhi = 32*K//100 if c==1 else 6*(x+DXY)*(K//J)//100
        base += w*bhi
        for y in range(J,6*J,DXY):
            yl = grid[y][0]+2
            yr = grid[y+DXY][0]-2
            if 4*yr*b_inv > 5*P or yl*t_inv < P or 4*xr > 5*yl:
                continue
            h = up(K*(grid[y+DXY][1]+2),yr)
            sub = blo if yl*b_inv < P else 0
            entries.append((x,y,w,h,sub))
    x,y,w,h,sub = np.array(entries,dtype=np.int64).T.copy()
    assert np.all((h >= 0) & (h <= 7*K))
    assert np.all((sub >= 0) & (sub <= K))
    assert len(entries) <= (8*J//DXY)*(5*J//DXY)
    xy = 2*x*y*R
    norm2 = x*x + y*y-J*J
    lookup = exp_lookup()
    wh = ceil_prod(w,h)
    worst = 0
    for i in range(R):
        # r in [i/R,(i+1)/R]. The density factor decreases with r.
        exponent = ((xy+i*norm2)*i*DEN)//(2*(R*R-i*i)*J*J)
        density = lookup[np.minimum(exponent,16*DEN)]
        residual = np.maximum(0,(h*(i+1)+R-1)//R-sub)
        pieces = ceil_prod(ceil_prod(wh,residual),density)
        cost = int(pieces.sum())
        bound = up(cost*R,R+i) if c==1 else up(cost,2)
        worst = max(worst,bound)
    # All returned values before final division have scale K.
    first = up(base*DXY,K*J)
    pair = up(5*worst*DXY**2,2*J*J)
    return up(2*K + up(C*logs,1000) + first + pair + 1,recip)


if __name__ == "__main__":
    import sys
    validate()
    for m in (1000,10000,100000,1000000):
        if sys.argv[1:] and str(m) not in sys.argv[1:]:
            continue
        for c in (1,2):
            for recip in (20,10):
                print(m,c,recip,integrate(c,recip,m),flush=True)
