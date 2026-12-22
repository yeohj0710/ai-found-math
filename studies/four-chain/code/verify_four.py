"""Check the four-chain bound using integer arithmetic and the eight-square theorem."""
from fractions import Fraction
from gzip import decompress
from itertools import combinations, product
from json import loads
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


# Columns 1..9 are side lengths. Columns 10..18 and 19..27 are
# left and bottom coordinates. Row entries are (right side, signed columns).
def before(i, j, axis):
    return (0, (axis+i, i, -(axis+j)))


def initial(a, b):
    rows = []
    for i in range(1, 10):
        rows.append((3, (9+i, i)))
        rows.append((3, (18+i, i)))
        # Baek, Koizumi and Ueoro, Theorem 1.1 for k=3, c=-1, scaled by 3.
        rows.append((8, tuple(j for j in range(1, 10) if j != i)))
    for group, axis in [([1, 2, 3, 4], 9), ([5, 6, 7], a), ([8, 9], b)]:
        rows.extend(before(i, j, axis) for i, j in zip(group, group[1:]))
    return rows


def verify(node, rows):
    check(type(node) is list and len(node) > 0, 'empty node')
    d = node[0]
    check(type(d) is int and d >= 0, 'invalid denominator')
    if d == 0:
        check(len(node) == 7, 'incomplete split')
        i, j = node[1:3]
        check(type(i) is int and type(j) is int and 1 <= i < j <= 9, 'bad pair')
        branches = [before(p, q, a) for a in (9, 18) for p, q in [(i, j), (j, i)]]
        return sum(verify(child, rows+[row]) for child, row in zip(node[3:], branches))

    check(len(node) % 2 == 1, 'incomplete leaf')
    rhs = 0
    coef = [0]*28
    for key, weight in zip(node[1::2], node[2::2]):
        check(type(key) is int and -27 <= key < len(rows), 'unknown inequality')
        check(type(weight) is int and weight >= 0, 'negative or invalid multiplier')
        bound, terms = rows[key] if key >= 0 else (3, (-key,))
        rhs += weight*bound
        for col in terms:
            coef[abs(col)] += weight if col > 0 else -weight
    check(min(coef[1:10]) >= d, 'a side coefficient is too small')
    check(min(coef[10:]) >= 0, 'negative coordinate coefficient')
    check(2*rhs <= 17*d, 'insufficient upper bound')
    return 1


def examples_and_constants():
    rows = [(0, 3, 4), (3, 4, 3), (7, 5, 2)]
    squares = [(j*d, y, d) for y, d, n in rows for j in range(n)]
    check(len(squares) == 9, 'wrong piece count')
    for x, y, d in squares:
        check(0 <= min(x, y) and max(x, y)+d <= 12, 'outside tray')
    for (x, y, d), (u, v, e) in combinations(squares, 2):
        check(x+d <= u or u+e <= x or y+d <= v or v+e <= y, 'overlap')
    check(sum(Fraction(d, 12) for _, _, d in squares) == Fraction(17, 6), 'sum')
    minimum = min(sum(Fraction(1, 1+n) for n in counts)
                  for counts in product(range(10), repeat=4) if sum(counts) <= 9)
    check(minimum == Fraction(5, 4), 'incorrect triangle factor')
    s = Fraction(573, 1000)
    v = 2*s/(s+Fraction(1, 2))
    budget = Fraction(3, 4)-s*s-(2-s)**2/5
    waste = Fraction(5, 16)*s*s*(v*v-1)
    check(budget-waste == Fraction(-2815782211, 92106320000000), 'cutoff')
    # After denominators are cleared, each side has degree at most four.
    # Agreement at five distinct points proves the polynomial identity.
    delta = Fraction(1, 12)
    for x in (-1, 0, 1, 2, 3):
        s = Fraction(x+4, 12)
        v = s/(s-delta)
        difference = ((2+delta-s)**2/5+s*s+Fraction(5, 16)*s*s*(v*v-1)
                      - Fraction(3, 4))
        check(1658880*(s-delta)**2*difference ==
              96*x**4+594*x**3+943*x*x+88*x+64, 'quartic expansion')
    check(943-594 == 349 and 88**2 < 4*349*64, 'quadratic lower bound')


def main():
    examples_and_constants()
    data = loads(decompress(Path(__file__).with_name('nine.json.gz').read_bytes()))
    check(len(data) == 4, 'missing orientations')
    total = 0
    for tree, (a, b) in zip(data, product((9, 18), repeat=2)):
        count = verify(tree, initial(a, b))
        print('H' + ('H' if a == 9 else 'V') + ('H' if b == 9 else 'V'), count)
        total += count
    print('PASS:', total, 'leaves. The bound is 17/6 in the unit square.')


if __name__ == '__main__':
    main()
