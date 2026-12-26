"""Exact cross-checks for uniform lotteries in three-candidate metric voting.

Run with Python 3.12 and SymPy 1.14.0, without -O. No files or network
are required. All assertions use exact arithmetic. Printed decimals
are for orientation. This is a check of the algebra and a finite example,
not a formalization of the proof.
"""

from itertools import combinations, permutations, product
from math import lcm

import sympy as s

if not __debug__:
    raise RuntimeError("Run without -O so assertions are enabled.")

one = s.ones(3, 1)
rank = tuple("".join(p) for p in permutations("123"))
ids = "123"
a, b, x, y, z, r, h, v = s.symbols("a b x y z r h v")
rat = s.Rational


def same(f, g=0):
    assert s.cancel(f - g) == 0, (f, g)


def profile(ballots):
    """Construct pairwise comparisons, top shares and bottom shares from rankings."""
    M = s.Matrix(
        3,
        3,
        lambda i, j: sum(
            w for p, w in ballots.items() if p.index(ids[i]) < p.index(ids[j])
        ),
    )
    top = s.Matrix([sum(w for p, w in ballots.items() if p[0] == k) for k in ids])
    last = s.Matrix([sum(w for p, w in ballots.items() if p[-1] == k) for k in ids])
    return M, top, last


def row_metric(subset, order):
    """Voter-to-candidate distances for the witness associated with the given subset."""
    first = set(order[: len(subset)]) == subset
    end = max(order.index(i) for i in subset)
    return [int(not first) + 2 * int(order.index(i) > end) for i in ids]


# Section 1. Check the six witnesses, including all bipartite 3-hop inequalities.
subsets = [set(k) for k in ids] + [set(ids) - {k} for k in ids]
for subset in subsets:
    rows = [row_metric(subset, order) for order in rank]
    for u, w, i, j in product(rows, rows, range(3), range(3)):
        assert u[i] <= u[j] + w[j] + w[i]
    for order, u in zip(rank, rows):
        assert [u[int(k) - 1] for k in order] == sorted(u)
        M, t, ell = profile({order: 1})
        j = subsets.index(subset)
        if j < 3:
            assert min(u) == 1 - t[j]
            assert s.Matrix(u) - min(u) * one == 2 * M[j, :].T
        else:
            i = j - 3
            assert min(u) == 1 - ell[i]
            assert s.Matrix(u) - min(u) * one == 2 * ell[i] * s.eye(3)[:, i]

# In the ordering 0,s,s+r the two coefficient vectors of the largest gap
# dominate every competing linear form and occur for an actual pair.
for order in rank:
    X = {"1": (0, 0), "2": (1, 0), "3": (1, 1)}
    gaps = [
        tuple(X[i][k] - X[j][k] for k in (0, 1))
        for i in order
        for j in order[order.index(i) :]
    ]
    mx = (int(order[0] != "1"), int(order[-1] != "3"))
    assert mx in gaps and all(i <= mx[0] and j <= mx[1] for i, j in gaps)
    assert min(X[j] for j in order[order.index("2") :]) == (
        int(order.index("1") < order.index("2")),
        0,
    )
    assert min(X[j] for j in order[order.index("3") :]) == (
        int(order.index("1") < order.index("3")),
        int(order[-1] == "3"),
    )
print("PASS 6 witnesses, 3-hop inequalities, gap and increment identities")

# Sections 2 and 3. Exercise the row dependence for all six rankings with arbitrary signed weights.
wvar = s.Matrix(s.symbols("w1 w2 w3"))
for order in rank:
    M = profile({order: 1})[0]
    same(2 * (wvar.T * M.T * wvar)[0], sum(wvar) ** 2 - wvar.dot(wvar))
Mxyz = s.Matrix([[0, x, 1 - y], [1 - x, 0, z], [y, 1 - z, 0]])
same(Mxyz.det(), x * y * z + (1 - x) * (1 - y) * (1 - z))
for i, j in permutations(range(3), 2):
    mat = Mxyz.subs({(x, y, z)[i]: 0, (x, y, z)[j]: 1})
    assert any(mat[k, :].is_zero_matrix or mat[:, k].is_zero_matrix for k in range(3))


def rename(ballots, names):
    return tuple(sorted("".join(names[int(i) - 1] for i in p) for p in ballots))


orbits = {}
for triple in combinations(rank, 3):
    rep = min(rename(triple, names) for names in rank)
    orbits[rep] = orbits.get(rep, 0) + 1
assert list(orbits.values()) == [6, 6, 6, 2]
# Use h for the share denoted s in the paper.
H0 = (
    r**3
    + 2 * r**2 * h
    + 2 * r * h**2
    - 3 * r * h * v
    + h**3
    - h**2 * v
    - h * v**2
    + v**3
)
table = {
    ("123", "132", "213"): (
        h * v,
        r**3
        + 3 * r**2 * h
        + 2 * r**2 * v
        + 3 * r * h**2
        + r * h * v
        + 2 * r * v**2
        + h**3
        + v**3,
    ),
    ("123", "132", "231"): (v * (r + h), H0 + r * h),
    ("123", "213", "312"): (v * (r + h), H0),
    ("123", "231", "312"): (
        r * h + r * v + h * v,
        r**2 + h**2 + v**2 - r * h - r * v - h * v,
    ),
}
assert orbits.keys() == table.keys()
coordinates = [
    (r + h, 0, r + v),
    (r + h, v, r + v),
    (r + v, v, r + h),
    (r + v, h + v, r + h),
]
for (rep, (D, gap)), xyz in zip(table.items(), coordinates, strict=True):
    M, t, _ = profile(dict(zip(rep, (r, h, v))))
    assert (M[0, 1], M[2, 0], M[1, 2]) == xyz
    same((M.det() - D).subs(v, 1 - r - h))
    same((sum(M.adjugate() * (one - t)) - 2 * M.det() - gap).subs(v, 1 - r - h))
print("PASS row dependence, singular faces and all 20 triples:", orbits)

# Section 10. Reconstruct the three cases of Section 5.3 of
# arXiv:2111.03694v1 from rankings and check the displayed polynomials.
cases = [
    (
        [1 - y, z, y - z],
        x**2 * (1 - y + z)
        - x * (y - z - 1) * (y + z - 2)
        + y * (2 * y - 3)
        + (z - 1) * z
        + 2,
    ),
    (
        [x, z, 1 - x - z],
        x**2 * (y + z - 1)
        + x**3
        + x * (-y * z + z - 1)
        - (y * (z - 1) - 2 * z) * (y + z)
        - 2 * y
        - 3 * z
        + 2,
    ),
    (
        [x, 1 - x, 0],
        x**2 * (y - z + 2)
        + x * ((y - 1) * y - (z - 3) * z - 3)
        + y * (z - 1)
        + (z - 2) * z
        + 2,
    ),
]
supports = [
    {"132": 1 - y, "231": z, "321": 1 - x - z, "312": x + y - 1},
    {"132": x, "231": x + y + z - 1, "321": 1 - x - z, "213": 1 - x - y},
    {"123": x + z - 1, "132": 1 - z, "231": y, "213": 1 - x - y},
]
for (top, numerator), support in zip(cases, supports, strict=True):
    matrix, first, _ = profile(support)
    same(sum(support.values()), 1)
    assert (matrix - Mxyz).applyfunc(s.expand) == s.zeros(3)
    assert (first - s.Matrix(top)).applyfunc(s.expand) == s.zeros(3, 1)
    same(sum(matrix.adjugate() * (one - first)), numerator)
tau = s.Symbol("tau")
for i, point, val, direction, curvature in [
    (
        0,
        (rat(1, 2), 3 - s.sqrt(6), s.sqrt(6) - 2),
        s.sqrt(6) - rat(1, 2),
        (1, 1, 1),
        3 * (2 * s.sqrt(6) - 5),
    ),
    (1, (rat(1, 3),) * 3, 2, (1, 1, 0), -rat(2, 3)),
]:
    station = dict(zip((x, y, z), point))
    f = cases[i][1] - val * Mxyz.det()
    same(s.expand(f.subs(station)))
    for j in (x, y, z):
        same(s.expand(f.diff(j).subs(station)))
    d = s.Matrix(direction)
    H = s.hessian(f, (x, y, z)).subs(station)
    same(s.expand((d.T * H * d)[0]), curvature)
    assert curvature < 0 and H[0, 0] > 0
    line = {
        k: base + tau * e
        for k, base, e in zip((x, y, z), point, direction, strict=True)
    }
    gap = s.expand(f.subs(line))
    if i == 0:
        assert all(share.subs(station) > 0 for share in supports[0].values())
        same(gap, rat(3, 2) * (2 * s.sqrt(6) - 5) * tau**2)
        axial = s.expand(f.subs({x: point[0] + tau, y: point[1], z: point[2]}))
        same(axial, 2 * (s.sqrt(6) - 2) * tau**2)
    else:
        assert [s.expand(share.subs(line)) for share in supports[1].values()] == [
            rat(1, 3) + tau,
            2 * tau,
            rat(1, 3) - tau,
            rat(1, 3) - 2 * tau,
        ]
        same(gap, tau**2 * (6 * tau - 1) / 3)
    print(
        "PASS case",
        i + 1,
        "direction",
        direction,
        "second derivative of numerator gap",
        curvature,
    )
same(
    (cases[2][1] - 2 * Mxyz.det()).subs({z: 1 - x + r, y: 1 - x - h}),
    (2 * x - 1) ** 2 + (1 - x) * r**2 + x * h**2 + r * h + (1 - x) ** 2 * r + x**2 * h,
)
print("PASS case 3 nonnegative decomposition")

# Sections 3 and 4. Reconstruct the extremal family from rankings.
c = 1 - a - b
M, t, ell = profile({"132": a, "231": b, "321": c})
q = (M.inv() * (one - t)).applyfunc(s.factor)
w = (M.T.inv() * one).applyfunc(s.factor)
F = s.factor(sum(q))
u = 2 / F
p = (q / F).applyfunc(s.factor)
R = a**6 - 2 * a**4 + 8 * a**3 + 10 * a**2 - 3
b0 = (1 + a - a**2) / (2 * (1 + a))
g = (a**4 - 6 * a**3 - a**2 + 2 * a - 3) / (4 * a * (a - 1) * (a + 1))
assert M == s.Matrix([[0, a, a], [1 - a, 0, b], [1 - a, 1 - b, 0]])
assert t == s.Matrix([a, b, c]) and ell == s.Matrix([1 - a, a, 0])
same(M.det(), a * (1 - a))
same(q[1], (a**2 + a * b - a + b) / a)
same(q[2], (1 + a) * c / a)
same(w[0], (1 - a - b * (1 - b)) / (a * (1 - a)))
same(w[1], (1 - b) / (1 - a))
same(w[2], b / (1 - a))
same(F, ((1 + a) * b**2 + (a**2 - a - 1) * b + a**2 - a + 1) / (a * (1 - a)))
same(F, g + (1 + a) / (a * (1 - a)) * (b - b0) ** 2)
same(g.diff(a), R / (4 * a**2 * (a - 1) ** 2 * (a + 1) ** 2))
same(R.diff(a), 2 * a * (3 * a**4 - 4 * a**2 + 12 * a + 10))
assert g.subs(a, rat(1, 2)) < 2
assert s.Poly(R, a).count_roots(0, 1) == 1
lo, hi = rat(47335594111, 10**11), rat(47335594112, 10**11)
assert R.subs(a, lo) < 0 < R.subs(a, hi)
for _ in range(56):
    mid = (lo + hi) / 2
    if R.subs(a, mid) < 0:
        lo = mid
    else:
        hi = mid


# Exact rational bounds by termwise evaluation on the isolating interval.
# Reduction modulo R is only used at the specified root.
def bounds_poly(poly):
    low = high = s.S.Zero
    for (i,), k in s.Poly(poly, a, domain=s.QQ).terms():
        low += k * (lo if k >= 0 else hi) ** i
        high += k * (hi if k >= 0 else lo) ** i
    return low, high


def bounds(expr):
    top, bot = s.fraction(s.cancel(expr.subs(b, b0)))
    L, U = bounds_poly(s.rem(top, R, a))
    d, e = bounds_poly(s.rem(bot, R, a))
    assert d * e > 0
    values = [n / m for n, m in product((L, U), (d, e))]
    return min(values), max(values)


def check(name, expr, lower, upper):
    lower_bound, upper_bound = bounds(expr)
    assert rat(lower) < lower_bound <= upper_bound < rat(upper), (
        name,
        lower_bound,
        upper_bound,
    )
    print(name, "~", s.N((lower_bound + upper_bound) / 2, 16))


def at_root_zero(expr):
    assert bounds(expr) == (0, 0)


check("alpha", a, "0.47335594111290", "0.47335594111291")
check("b", b, "0.42396072098584", "0.42396072098586")
check("c", c, "0.10268", "0.10269")
check("beta", F, "1.94907440291342", "1.94907440291343")
check("u", u, "1.026128092909359", "1.026128092909360")
for i in range(3):
    check(
        "w" + str(i + 1),
        w[i],
        ["1.132", "1.093", "0.804"][i],
        ["1.134", "1.095", "0.806"][i],
    )
    check(
        "q" + str(i + 1),
        q[i],
        ["0.836", "0.792", "0.319"][i],
        ["0.837", "0.794", "0.321"][i],
    )
    check(
        "p" + str(i + 1),
        p[i],
        [".42917", ".40684", ".16398"][i],
        [".42918", ".40685", ".16399"][i],
    )
    check("slack" + str(i + 1), 1 - ell[i] - ell[i] * q[i], "0", "1.01")
# Section 6. Differentiate along the three missing rankings.
for good, bad in [("132", "123"), ("231", "213"), ("321", "312")]:
    dM = profile({bad: 1, good: -1})[0]
    check("derivative " + bad, -(w.T * dM * q)[0], "0.01", "1")
# Section 5. Derivative of optimal probabilities at the maximum.
same(p[0], 1 - u * (1 - a) / (2 * a))
same(p[2], (u * (1 - b) / 2 - (1 - a) * p[0]) / b)
for e in (a, b):
    at_root_zero(u.diff(e))
J = p[:2, :].jacobian((a, b)).applyfunc(s.factor)
j0 = u / (2 * a**2)
J_formula = s.Matrix([[j0, 0], [(c * j0 - p[0]) / b, (u / 2 + p[2]) / b]])
for expr in J - J_formula:
    at_root_zero(expr)
at_root_zero(J.det() - u * (u / 2 + p[2]) / (2 * a**2 * b))
check("det J", J.det(), "3.65668", "3.65669")

# Lemma 4. With integer deviations of sum -1, these identities
# give the three exhaustive sign cases in the paper.
delta = s.Matrix([x, y, -1 - x - y])
same((M * delta)[0], a * (-1 - x))
same((M * delta)[2], (1 - a) * x + (1 - b) * y)
same((M * delta)[1], c * x + b * (-1 - y))
print("PASS integer deviation identities for removing one ticket")


# Sections 6 and 7. Check the strengthened rounding bound on entire fractional-part polygons.
# On each polygon the inequalities are affine for fixed (a,b), and conversely.
# The largest (sum 1) or smallest (sum 2) component fixes rho.
def vertices(inequalities):
    lines = []
    for f in inequalities:
        f = s.expand(f)
        lines.append((f.coeff(x), f.coeff(y), f.subs({x: 0, y: 0})))
    pts = set()
    for (i, j, k), (ell_x, m, n) in combinations(lines, 2):
        det = i * m - j * ell_x
        if not det:
            continue
        X, Y = (j * n - k * m) / det, (k * ell_x - i * n) / det
        if all(u * X + v * Y + w >= 0 for u, v, w in lines):
            pts.add((X, Y))
    return pts


nverts = 0
for total in [1, 2]:
    f = s.Matrix([x, y, total - x - y])
    if total == 2:
        column = M * (s.eye(3)[:, 2] - f)
        for value, expected in zip(
            column,
            (-a * (1 - x), -c * x - b * (1 - y), -(1 - a) * x - (1 - b) * y),
            strict=True,
        ):
            same(value, expected)
    for k in range(3):
        base = list(f) + list(one - f)
        if total == 1:
            rho = 1 - f[k]
            base += [f[k] - fi for fi in f]
            parts = [(-f, [])]
        else:
            rho = f[k]
            base += [fi - f[k] for fi in f]
            parts = [
                (s.eye(3)[:, 2] - f, [1 - f[0] - rho / 4]),
                (s.eye(3)[:, 0] - f, [rho / 4 - 1 + f[0]]),
            ]
        for branch, (delta, extra) in enumerate(parts):
            # m' - v for the separate N-ticket rounding rule
            nearest = (s.eye(3)[:, k] if total == 1 else one - s.eye(3)[:, k]) - f
            same(sum(nearest))
            same(sum(delta), -1)
            checks = M * delta + rho * one / 20
            pts = vertices(base + extra)
            if total == 2 and k == 0 and branch == 1:
                # f1=min(f) <= 2/3 excludes 1-f1 <= f1/4.
                assert not pts
                continue
            assert pts
            for X, Y in pts:
                point = {x: X, y: Y}
                assert max(map(abs, nearest.subs(point))) <= rho.subs(point)
                assert max(map(abs, delta.subs(point))) <= 1
            for aa, bb in product((47, 48), (42, 43)):
                fixed = checks.subs({a: rat(aa, 100), b: rat(bb, 100)})
                for X, Y in pts:
                    assert all(el <= 0 for el in fixed.subs({x: X, y: Y}))
                    nverts += 1
print(
    "PASS uniform rounding inequality on all polygon products:", nverts, "vertex checks"
)

# Sections 8 and 9. Irreducibility and the quadratic form.
# Reduce expressions in the field Q[a]/(R) to keep matrix products small.
mod = s.Poly(R, a, modulus=13)
assert mod.is_irreducible
X = s.Poly(a, a, modulus=13)
power = X
for j in range(1, 7):
    power = (power**13).rem(mod)
    if j in (2, 3):
        expected = {
            2: -2 * a**5 - 3 * a**4 + 2 * a**3 + 5 * a**2 + 1,
            3: 3 * a**5 + a**4 - 2 * a**3 - 6 * a**2 + 2 * a - 2,
        }
        assert power == s.Poly(expected[j], a, modulus=13)
        assert (power - X).gcd(mod).is_one
assert power == X
polys = [
    a**4 - 6 * a**3 - a**2 + 2 * a - 3,
    a**4 - 2 * a**3 - 5 * a**2 - 2 * a + 1,
    2 * (a - 1) * (a + 1) * (a**2 - a + 1),
]
for i in (0, 1):
    same(p[i].subs(b, b0) * polys[0], polys[i + 1])
coef = s.Matrix([s.Poly(f, a).all_coeffs() for f in polys])
assert coef[:, 0:3].det() == 48
print("PASS irreducibility modulo 13 and rational independence")


def field(expr):
    num, den = s.fraction(s.cancel(expr.subs(b, b0)))
    den = s.rem(den, R, a)
    return s.rem(s.rem(num, R, a) * s.invert(den, R, a), R, a)


JJ = J.applyfunc(field)
HH = s.hessian(-u, (a, b)).applyfunc(field)
same(-b0.diff(a), a * (a + 2) / (2 * (1 + a) ** 2))
v0 = s.Matrix([-b0.diff(a), 1])
H_formula = (
    2
    / g**2
    * (
        R.diff(a) / (4 * a**2 * (1 - a**2) ** 2) * s.diag(1, 0)
        + 2 * (1 + a) / (a * (1 - a)) * v0 * v0.T
    )
)
assert HH == H_formula.applyfunc(field)
inv = (JJ.adjugate() * field(1 / JJ.det())).applyfunc(field)
assert (JJ * inv).applyfunc(field) == s.eye(2)
GG = (inv.T * HH * inv).applyfunc(field)
assert GG[0, 1] == GG[1, 0]
g11, g12, g22 = GG[0, 0], GG[0, 1], GG[1, 1]
check("G11", g11, "2.99821", "2.99822")
check("G12", g12, ".94671", ".94672")
check("G22", g22, "2.44018", "2.44019")
# Bound the endpoint using only the printed intervals.
d_min = rat("2.99821") * rat("2.44018") - rat(".94672") ** 2
h_max = (
    rat("2.99822")
    * rat("2.44019")
    * (rat("2.99822") + rat("2.44019") - 2 * rat(".94671"))
)
assert d_min > 0 and h_max / (8 * d_min) < rat(".505")
check(
    "second-order limsup",
    field(g11 * g22 * (g11 + g22 - 2 * g12) / (8 * GG.det())),
    ".50498485084560",
    ".50498485084562",
)
g1, g2, g3, i, j = s.symbols("g1 g2 g3 i j")
mat = s.Matrix([[g1, g2], [g2, g3]])
center = mat.inv() * s.Matrix([g1, g3]) / 2


def Q(vec):
    return (vec.T * mat * vec)[0]


same(Q(center) / 2, g1 * g3 * (g1 + g3 - 2 * g2) / (8 * mat.det()))
same(
    Q(s.Matrix([i, j]) - center) - Q(center),
    (g1 - g2) * i * (i - 1) + (g3 - g2) * j * (j - 1) + g2 * (i + j) * (i + j - 1),
)
point = s.Matrix([x, y])
vertices_Q = [s.zeros(2, 1), s.eye(2)[:, 0], s.eye(2)[:, 1]]
same(
    sum(
        weight * Q(vertex - point)
        for weight, vertex in zip((1 - x - y, x, y), vertices_Q, strict=True)
    ),
    Q(center) - Q(point - center),
)
print("PASS lattice covering identities")

# Finite regression example, deliberately separate from the general proof.
# Rebuild six cost rows from distances. Compare the predicted exact value
# to all 617716 possible lists for K=1110, using integer comparisons only.
ballots = {"132": 19, "231": 17, "321": 4}
at40 = {a: rat(19, 40), b: rat(17, 40)}
q40 = q.subs(at40)
assert q40 == s.Matrix([481, 453, 177]) / 570
assert min(w.subs(at40)) > 0
assert all(ell[i].subs(at40) * (1 + q40[i]) < 1 for i in range(3))
p40 = p.subs(at40)
N = lcm(*(int(i.q) for i in p40))
K = N - 1
assert K == 1110
target = s.cancel(1 + rat(N, K) * u.subs(at40))
assert target == rat(75, 37)
rows = []
for subset in subsets:
    costs = [
        sum(weight * row_metric(subset, order)[i] for order, weight in ballots.items())
        for i in range(3)
    ]
    rows.append([int(target.q) * cost - int(target.p) * min(costs) for cost in costs])
tested = matches = 0
for i in range(N):
    for j in range(N - i):
        k = K - i - j
        tested += 1
        best = None
        for c1, c2, c3 in rows:
            diff = c1 * i + c2 * j + c3 * k
            if diff > 0:
                break
            if best is None or diff > best:
                best = diff
        else:
            assert best == 0
            matches += 1
assert tested == (K + 1) * (K + 2) // 2 and matches == 4
print(
    "PASS finite profile",
    ballots,
    "K",
    K,
    "exact ratio",
    target,
    "lists",
    tested,
    "minimizers",
    matches,
)
print("All checks passed.")
