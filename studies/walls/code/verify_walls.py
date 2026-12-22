"""Rational checks for the four finite angle cutoffs. No third-party packages."""
from fractions import Fraction as F
from math import asin, degrees

# m, h, a, r. Use q = sin(theta) cos(theta).
cases = [
    (0, F(1,20), F(3,10), F(7,36)),
    (1, F(1,17), F(5,17), F(6,25)),
    (2, F(1,14), F(2,7), F(5,16)),
    (3, F(1,12), F(11,40), F(40,89)),
]


def check(ok, where):
    if not ok:
        raise ValueError(where)


def verify(m, h, a, r):
    p = F(2,11)
    b = h*h/(2*r)
    budget = 1 - 6*a + 10*a*a
    check(0 < h <= F(1,12) and 0 < a <= F(3,10), 'scales')
    check(F(1,16) < r <= F(1,2), 'steep slopes')
    check(4*h-4*h*h - (14-2*m)*b - 2*m*a*h == budget, 'frame identity')
    check((1-2*h)**2 > 2*F(29,50)**2, 'opposite walls imply d > .58')
    check((1-2*h)**2 > F(9,5)*F(3,5)**2, 'opposite walls imply q > .4')
    check(5*h*h < (F(29,50)-a)**2, 'opposite wall cost')
    check(p > h and 8*(p-h)**2 >= a*a, 'corner near edge')
    check(a > p and (a-p)**2 >= b, 'corner far edge')
    check(a > h and (a-h)**2 >= h*h, 'small pieces')
    check(2*a*h > b, 'exceptional piece allowance')
    check(F(10,7)**2 >= 2, 'chord estimate')
    check(F(10,7)*a*h + h*h/2 <= 2*a*h-b, 'one-wall chord bound')
    check(a+h > p and (a+h-p)**2 > b, 'exceptional piece minimum')
    check(a+h < F(9,20) and (F(9,20)-a-h)**2 > b, 'exceptional piece maximum')
    check(h*h < F(19,100)*(2*a*h-b), 'exceptional piece tilt')
    check(h+F(9,20)*F(19,100) < p, 'exceptional corner')
    # This last conversion is for display only.
    print(f'm={m}: b={b}, q < {r}, angle cutoff about {degrees(asin(float(2*r)))/2:.6f} degrees')


def larger():
    p, h, a = F(3,5), F(2,9), F(8,9)
    check((4-2*h)**2 > 8, 'opposite walls')
    check(8*(p-h)**2 > 1 and (a-p)**2 > F(1,13), 'ordinary piece')
    check((F(8,5)-1-h)**2 > F(1,13), 'upper side bound')
    check(h + F(8,5)/6 < p, 'exceptional corner')
    check(2*4**2 + 26*4 - 35 > 0, 'single strip polynomial at 4')
    k = 8
    check(2-F(4,k*k)-F(4,k)-F(2*(k+2),k*(k-1)) > 1, 'explicit case')
    # Regression examples only. The general identity is proved algebraically.
    for k in range(4, 101):
        for m in range(k+1):
            t, N = 2*k-m, k*k+5-2*m
            h = 1/(t+F(2,k))
            a = t*h
            r = F(N,2*t*t)
            b = h*h/(2*r)
            check(F(1,8) < r < F(1,2), 'angle range')
            check(4*k*h-4*h*h-N*b-2*m*a*h == k*k-2*a*k*k+(k*k+1)*a*a,
                  'general frame identity')


if __name__ == '__main__':
    for row in cases:
        verify(*row)
    larger()
    print('PASS: four rows, selected constants and identity examples for k=4..100.')
