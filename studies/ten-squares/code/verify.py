"""Exact verifier for the ten-square grid bound. Python 3, no packages."""
import json
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Form(dict):
    """Integer or rational affine forms with the constant named 'one'."""
    def __add__(self, other):
        out = Form(self)
        for name, value in other.items():
            out[name] = out.get(name, 0) + value
        return out

    def __rmul__(self, scalar):
        return Form({key: scalar * value for key, value in self.items()})

    def __sub__(self, other):
        return self + (-1) * other


def inequalities(a, b, z):
    """Derive all inequalities, signed so that each left side is <= 0."""
    one, X, Y = (Form({name: 1}) for name in ('one', 'X', 'Y'))
    U = (1 + z) * one
    x, y, u, right, top = {}, {}, {}, {}, {}
    fixed, choices = {}, {}
    cells = list(product(range(3), repeat=2))
    for i, j in cells:
        tag = f'{i}{j}'
        x[i,j], y[i,j], u[i,j] = (Form({k + tag: 1}) for k in 'xyu')
        right[i,j] = x[i,j] + u[i,j]
        top[i,j] = y[i,j] + u[i,j]
    fixed['R'] = (-1) * sum(u.values(), Form()) - (1 + z*z/2) * one
    for i, j in cells:
        tag = f'{i}{j}'
        if i == 0:
            fixed['W' + tag] = (-1) * x[i,j]
        if j == 0:
            fixed['S' + tag] = (-1) * y[i,j]
        fixed['E' + tag] = right[i,j] - x.get((i+1,j), Form())
        fixed['N' + tag] = top[i,j] - y.get((i,j+1), Form())
        if i < 2 and j < 2:
            choices['A' + tag] = (right[i,j] - x[i+1,j+1], top[i,j] - y[i+1,j+1])
            choices['B' + tag] = (right[i,j+1] - x[i+1,j], top[i+1,j] - y[i,j+1])
        if i in (a-1, a) and j in (b-1, b):
            p = right[i,j] - X if i < a else X + U - x[i,j]
            q = top[i,j] - Y if j < b else Y + U - y[i,j]
            slant = p + z*q if (i < a) == (j < b) else z*p + q
            choices['T' + tag] = (p, q, slant - z*one)
    if a == 0:
        fixed['wallx'] = (-1) * X
    if b == 0:
        fixed['wally'] = (-1) * Y
    options = {key + str(i): f for key, fs in choices.items() for i, f in enumerate(fs)}
    return {**fixed, **options}, {key: len(fs) for key, fs in choices.items()}


def verify_case(a, b, certificates):
    # Interpolate 2*(1+h)^2 * F(h/(1+h)) at 0, 1 and infinity.
    F0, choices = inequalities(a, b, Fraction(0))
    Fhalf, _ = inequalities(a, b, Fraction(1, 2))
    F1, _ = inequalities(a, b, Fraction(1))
    rows = {}
    for key in F0:
        triple = (2*F0[key], 8*Fhalf[key] - 2*F0[key] - 2*F1[key], 2*F1[key])
        rows[key] = []
        for power, form in enumerate(triple):
            for name, coefficient in form.items():
                require(int(coefficient) == coefficient, 'nonintegral row')
                rows[key].append((power, name, int(coefficient)))

    # A bit for each certificate. Delete those requiring a different option.
    full = (1 << len(certificates)) - 1
    available = {key: [full]*n for key, n in choices.items()}
    for number, weights in enumerate(certificates):
        degree = len(weights['R']) - 1
        require(weights['R'][0] > 0 and weights['R'][-1] > 0, 'missing strict row')
        total = defaultdict(int)
        for key, vector in weights.items():
            require(len(vector) == degree+1, 'incorrect degree')
            require(all(type(v) is int and v >= 0 for v in vector), 'invalid weight')
            if key[:-1] in choices:
                for i in range(choices[key[:-1]]):
                    if i != int(key[-1]):
                        available[key[:-1]][i] &= ~(1 << number)
            for d, w in enumerate(vector):
                for power, name, value in rows[key]:
                    total[d+power, name] += value*w
        for (_, name), value in total.items():
            require(value >= 0 if name == 'one' else value == 0,
                    f'failed identity {a}{b}, certificate {number}')

    count = 0
    for assignment in product(*available.values()):
        matches = full
        for mask in assignment:
            matches &= mask
        require(matches, 'uncovered combination')
        count += 1
    print(f'cell {a}{b}: {len(certificates)} identities, {count} combinations')
    return count


def main():
    data = json.loads(Path(__file__).with_name('ten.json').read_text(encoding='ascii'))
    cases = [(0, 0), (0, 1), (0, 2), (1, 1)]
    total = sum(verify_case(a, b, data[f'{a}{b}']) for a, b in cases)
    require(total == 256 * (3 + 9 + 9 + 81), 'incomplete count')
    print(f'PASS: {total} combinations, full closed slope interval [0,1].')


if __name__ == '__main__':
    main()
