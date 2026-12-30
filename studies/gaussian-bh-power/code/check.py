"""Exact exponent arithmetic for the two-cutoff probability comparison."""
from fractions import Fraction as F
from pathlib import Path
import csv
import io
import sys

# Powers in the order w, H, X, lambda. Products add the vectors.
def mon(w=0, H=0, X=0, lam=0):
    return tuple(map(F, (w, H, X, lam)))


def product(*xs):
    return tuple(map(sum, zip(*xs)))


def power(x, exponent):
    return tuple(exponent * y for y in x)


def compare():
    w, h, x, lam = mon(w=1), mon(H=1), mon(X=1), mon(lam=1)
    half = F(1, 2)
    inv = lambda a: power(a, -1)
    root = lambda a: power(a, half)
    # B^3 = w/H from w H/B = w H^(3/2) (B/w)^(1/2).
    block = power(product(w, inv(h)), F(1, 3))
    low = product(block, inv(w))
    shift = product(h, lam)
    copies = inv(product(power(h, F(3, 2)), root(lam)))
    radius = inv(root(lam))
    sigma = inv(root(h))
    image_shift = product(copies, shift, radius)
    assert product(image_shift, inv(sigma)) == mon()
    assert product(power(h, 2), lam, inv(shift)) == h
    grids = product(w, h, inv(block))
    bottom = product(w, power(h, F(3, 2)), root(low))
    assert grids == bottom == mon(F(2, 3), F(4, 3))
    prior = product(power(h, F(5, 2)), inv(x), inv(root(lam)))
    higher = product(inv(copies), prior)
    all_higher = product(w, h, higher)
    top = product(power(h, F(5, 2)), inv(x), power(h, 2))
    assert higher == mon(H=4, X=-1)
    assert top == mon(H=F(9, 2), X=-1)
    assert all_higher == mon(w=1, H=5, X=-1)
    assert product(block, inv(root(w))) == mon(F(-1, 6), F(-1, 3))
    assert product(block, h, inv(w)) == product(h, low)
    return [
        ('block length', block),
        ('lowest cutoff', low),
        ('translation spacing', shift),
        ('number of positive shifts', copies),
        ('largest scaled shift', image_shift),
        ('grid cost per group', grids),
        ('lowest cutoff cost per group', bottom),
        ('one higher cutoff per cell', higher),
        ('last aligned case per cell', top),
        ('higher cutoffs per group', all_higher),
    ]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator='\n')
    out.writerow(('quantity', 'w', 'H', 'X', 'lambda'))
    rows = compare()
    for name, exponents in rows:
        out.writerow((name, *exponents))
    if sys.argv[1:] == ['show']:
        print(buf.getvalue(), end='')
    elif not sys.argv[1:]:
        ref = Path(__file__).with_name('rates.csv').read_text(encoding='utf-8')
        assert buf.getvalue() == ref
        print(f"Matched {len(rows)} exponent vectors.")
    else:
        raise SystemExit("Usage: python -B check.py [show]")


if __name__ == '__main__':
    main()
