"""Verify every integer enclosure, including all printed data."""
from lower import integrate as lower, CASES
from upper import integrate as upper, validate
from pathlib import Path
import csv
import sys


def main():
    if not __debug__:
        raise SystemExit("Leave assertions enabled.")
    validate()
    src = Path(__file__).with_name("bounds.csv")
    with src.open(encoding="utf-8", newline="") as f:
        data = list(csv.reader(f))
    rows = [tuple(int(x) for x in row) for row in data[1:]]
    assert tuple(row[:6] for row in rows) == CASES
    mode = sys.argv[1:]
    if mode not in ([], ["lower"], ["upper"]):
        raise SystemExit("usage: python check.py [lower|upper]")
    for j, row in enumerate(rows):
        m, c, d, b, rho, mu, lo, hi = row
        assert lo > 10**7 and hi < 10**6 and lo < hi*d*10
        if mode != ["upper"]:
            assert lower(row[:6], 1 if m == 1000 else 3) // 10**19 == lo, j
        if mode != ["lower"]:
            assert upper(c, d, m) == hi, j
    print("Verified", len(rows), "rows", " ".join(mode or ["lower and upper"]))


if __name__ == "__main__":
    main()
