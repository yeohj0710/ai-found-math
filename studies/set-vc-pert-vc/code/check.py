"""Finite checks for the SET-VC / PERT-VC separation. Standard Python only."""
from itertools import combinations, product
from random import Random


def shattered(family, bits):
    return len({row & bits for row in family}) == 1 << bits.bit_count()


def sets_of_size(n, d):
    return [sum(1 << i for i in subset) for subset in combinations(range(n), d)]


def exhaustive_cover():
    # Use ordered tuples with replacement, independently of the analytic bound.
    n = 4
    masks = {d: sets_of_size(n, d) for d in (2, 3)}
    counts = {}
    for d in masks:
        for t in product(range(n), repeat=d):
            mask = sum(1 << i for i in set(t))
            counts[d, mask] = counts.get((d, mask), 0) + 1
    for code in range(1 << (1 << n)):
        family = [a for a in range(1 << n) if code >> a & 1]
        b = max((a.bit_count() for a in family), default=0)
        for d, subsets in masks.items():
            if any(shattered(family, s) for s in subsets):
                continue
            covered = sum(c for (degree, mask), c in counts.items()
                          if degree == d and any(a & mask == mask for a in family))
            assert covered * n <= d * (2 ** (d-1)) * b * n**d
    print("Cover inequality: 65536 families on four points, d=2,3")


def exhaustive_edits():
    # The small case has no nontrivial guarantee. Look for actual failures.
    lines = [sum(1 << (2*x + (a*x+b) % 2) for x in range(2))
             for a, b in product(range(2), repeat=2)]
    pairs = sets_of_size(4, 2)
    assert any(shattered(lines, pair) for pair in pairs)
    failures = 0
    for flips in product((0, 1, 2, 4, 8), repeat=4):
        edited = [line ^ flip for line, flip in zip(lines, flips)]
        failures += not any(shattered(edited, pair) for pair in pairs)
    assert 0 < failures < 625
    print("q=2, d=2, k=1: VC dropped in", failures, "of 625 assignments")


def graph(q, coeff):
    row = []
    for x in range(q):
        y = 0
        for a in reversed(coeff):
            y = (y*x+a) % q
        row.append(q*x+y)
    return row


def edit_test(q, d, k, seed):
    assert 0 <= k <= q-d and (q-k-d+1)**d > d * 2**d * q**(d-1)
    rng = Random(seed)
    # Retain just the first row's possible d-subsets as candidates.
    # Update one bit per observed trace. Do not store the entire plane family.
    candidates = None
    seen = []
    num = 0
    for coeff in product(range(q), repeat=d):
        row = graph(q, coeff)
        original = set(row)
        rng.shuffle(row)
        deletions = rng.randrange(k+1)
        edited = set(row[deletions:])
        while len(edited) < q+k-2*deletions:
            point = rng.randrange(q*q)
            if point not in original:
                edited.add(point)
        assert len(edited ^ original) == k
        if candidates is None:
            # Keep a small deterministic subset for the witness search.
            candidates = list(combinations(row[deletions:deletions+d+2], d))
            seen = [0]*len(candidates)
        for j, points in enumerate(candidates):
            trace = sum(1 << i for i, x in enumerate(points) if x in edited)
            seen[j] |= 1 << trace
        num += 1
    assert num == q**d
    goal = (1 << (1 << d)) - 1
    assert goal in seen
    witness = [divmod(p, q) for p in candidates[seen.index(goal)]]
    print(f"q={q}, d={d}, k={k}, seed={seed}: {num} rows, shattered {witness}")


def check_picture():
    points = [(1, 1), (3, 3)]
    patterns = ["".join(str(int((a*x+b) % 5 == y)) for x, y in points)
                for a, b in ((0, 2), (0, 1), (0, 3), (1, 0))]
    assert patterns == ["00", "10", "01", "11"]
    print("Figure traces:", *patterns)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O so that assertions are active.")
    exhaustive_cover()
    exhaustive_edits()
    check_picture()
    edit_test(101, 2, 50, 29)
    edit_test(37, 3, 2, 30)

