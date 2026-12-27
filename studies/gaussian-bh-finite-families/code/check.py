"""Numerical illustrations for the finite-family BH paper. Standard library only."""
import csv
from math import erfc, exp, floor, log, pi, sqrt
from pathlib import Path
import sys


def log_tail(x):
    """Work in log probabilities, including levels below floating-point range."""
    if x < 12:
        return log(erfc(x / sqrt(2)) / 2)
    term = total = 1.0
    for j in range(1, 12):
        term *= -(2 * j - 1) / (x * x)
        total += term
    return -0.5 * x * x - log(x) - 0.5 * log(2 * pi) + log(total)


def threshold(negative_log_tail):
    lo, hi = 0.0, sqrt(2 * negative_log_tail) + 1.0
    for _ in range(90):
        mid = (lo + hi) / 2
        if log_tail(mid) > -negative_log_tail:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def check_crossings():
    """Test the signal profile at nonintegral ranks away from equality."""
    cases = 0
    for m in (71, 257, 1021):
        count = floor(m / log(2*m))
        for q in (1e-4, 1e-15):
            for b in (1, 2):
                def cutoff(k):
                    return threshold(log(b*m / (q*k)))
                r = cutoff(m) / cutoff(1)
                critical = [cutoff(i) for i in range(1, m + 1)]
                for k in (1.25, 2.75, count - 0.25):
                    g = r * cutoff(k)
                    signals = [(1 + r)*t - g for t in critical[:count]]
                    assert min(signals) > 0
                    selected = max((i for i in range(1, count+1)
                                    if signals[i-1] >= critical[i-1]), default=0)
                    assert selected == floor(k)
                    for rank in (floor(k)+1, count, m):
                        x = critical[rank-1]
                        actual = sum(z >= x for z in signals)
                        ratio = exp(log_tail((g+x)/(1+r))-log_tail(x))
                        assert actual <= rank*ratio + 1e-9
                    cases += 1
    return cases


def table():
    for log_m in (8, 16, 32, 64, 128, 256):
        D = log_m ** 3
        for b in (1, 2):
            X = threshold(D + log(b))
            n = threshold(D + log(b) + log_m)
            assert abs(log_tail(n)-log_tail(X)+log_m) < 2e-8
            shape = X * sqrt((n-X)/(n+X)) / (b*sqrt(2*pi))
            leading = sqrt(log_m) / (2*b*sqrt(pi))
            yield [log_m, D, b, shape, leading, shape/leading]


def main():
    cases = check_crossings()
    rows = list(table())
    header = ["log_m_scale", "D", "tails", "shape_over_q", "asymptotic_over_q", "ratio"]
    if sys.argv[1:] == ["--table"]:
        out = csv.writer(sys.stdout, lineterminator="\n")
        out.writerow(header)
        for row in rows:
            out.writerow(row[:3] + [f"{v:.9f}" for v in row[3:]])
        return
    if len(sys.argv) != 1:
        raise SystemExit("Use no option or --table.")
    with Path(__file__).with_name("coefficients.csv").open(encoding="utf-8", newline="") as f:
        reader = csv.reader(f)
        assert next(reader) == header
        saved = list(reader)
    assert len(rows) == len(saved)
    for computed, reference in zip(rows, saved):
        assert len(reference) == len(header)
        assert all(abs(x-float(y)) < 2e-7 for x, y in zip(computed, reference))
    print(f"PASS  {cases} signal profiles and {len(rows)} coefficient rows")


if __name__ == "__main__":
    main()
