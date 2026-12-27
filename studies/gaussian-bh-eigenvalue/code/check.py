"""Finite exact-rational checks of identities in the eigenvalue paper."""
from fractions import Fraction as F
from itertools import product


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def lower_square():
    cases = 0
    for b, ratio, x, xk, w in product(
        [F(1, 10), F(1, 50), F(1, 1000)],
        [F(1, 3), F(2, 3), F(1, 10**5)],
        [F(1), F(15, 4), F(731), F(10**8)],
        [F(7, 2), F(231), F(10**10)],
        [F(-2), F(0), F(81, 7)],
    ):
        a = b * ratio
        tau2 = 1 - b*b
        c = 1 + a*b
        k = 1 - tau2/(c*c)
        mu = c*k*xk
        require(b*b <= k <= 3*b*b, "Range of kappa")
        require(4*c*c*k < F(1, 2), "Early signal bound")
        twice_left = x*x - (x-mu+b*w)**2/tau2 - k*xk*xk
        twice_right = (-(c*c-tau2)*(x-xk)**2
                       - 2*b*(w-a*x)*(c*x-mu) - b*b*(w-a*x)**2)/tau2
        require(twice_left == twice_right, "Equation (27)")
        require(xk-mu+b*a*xk == tau2*xk/c, "Center of crossing")
        nu2 = 1-a*a
        require(x*x - (x-a*w)**2/nu2 == w*w - (w-a*x)**2/nu2,
                "Equation (28) exponent")
        cases += 1
    return cases


def gaussian_identities():
    cases = 0
    for s, rho, x, z, delta in product(
        [F(1, 2), F(1, 100), F(1, 10**10)],
        [F(1, 10**6), F(1, 10**8)],
        [F(2), F(1000), F(10**12)],
        [F(-4), F(0), F(39, 7)],
        [F(-2), F(0), F(2)],
    ):
        # z here denotes a signed projection of the common Gaussian input.
        r2 = 1-s*s
        tau2 = s*s*(1+rho)**2
        nu2 = (tau2-s*s)/r2
        require(0 < nu2 < 1 and r2*(1-nu2) == 1-tau2, "Lifted covariance")
        # Normal log density ratio in (23) with a displacement of at most 2 ell.
        shift = delta*rho*s
        value = (z+shift)**2/tau2 - z*z/(s*s)
        require(value <= shift**2/(tau2-s*s) <= 2*rho, "Displaced densities")
        # The generator in (12) only depends on b_i through its squared length
        # and its scalar projection on g. Use z as that projection.
        a = F(2, 9)
        row = (x-a-z)/s
        require(r2*row/s-z == row/s+a-x, "Generator identity")
        cases += 1
    return cases


def telescope():
    cases = 0
    for times in product([F(-1), F(0), F(1, 7), F(2)], repeat=4):
        def f(j, t):
            return (t+j)**2/(j+1)
        for start in range(1, 5):
            for end in range(start, 5):
                left = sum(f(j-1, times[j-1])-f(j, times[j-1])
                           for j in range(start, end+1))
                right = f(start-1, times[start-1])-f(end, times[end-1])
                right += sum(f(j, times[j])-f(j, times[j-1])
                             for j in range(start, end))
                require(left == right, "Equation (9)")
                cases += 1
    return cases


if __name__ == "__main__":
    print("Lower-bound identities", lower_square())
    print("Gaussian identities", gaussian_identities())
    print("Telescoping intervals", telescope())
    print("All finite checks passed.")
