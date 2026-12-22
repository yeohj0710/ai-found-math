"""Two tries, elementary multiplicative weights, simultaneous interval rounding.

Each dictionary entry is (side, word) with the natural order of letters, including
for suffixes. A row must have selected prefix and suffix whose lengths add to at
least len(row) - gap. Empty matches are free. The matches may overlap.
"""

from __future__ import annotations
from dataclasses import dataclass


@dataclass
class Cover:
    selected: set
    lengths: dict
    guess: int
    doublings: int
    scale: int
    hits: int


def prepare(rows, gap):
    assert gap >= 0
    rows = list(dict.fromkeys(rows))
    ids = {}
    entries = []
    parent = []
    tests = set()
    for row in rows:
        m = len(row)
        if m <= gap:
            continue
        paths = []
        for side in (0, 1):
            path = []
            for k in range(1, m+1):
                key = side, (row[-k:] if side else row[:k])
                v = ids.get(key)
                if v is None:
                    v = ids[key] = len(entries)
                    entries.append(key)
                    parent.append(path[-1] if path else -1)
                path.append(v)
            paths.append(path)
        for t in range(gap+1, m+1):
            tests.add(tuple(paths[0][t-gap-1:] + paths[1][m-t:]))
    return rows, entries, parent, sorted(tests)


def approximate_weights(n, tests):
    """Integer weights and an upper bound within twice the integer optimum."""
    assert n and tests
    g = 1
    attempts = 0
    while g <= 2*n:
        weights = [1]*n
        wsum = n
        for _ in range(8*g*(1+(n-1).bit_length())):
            failed = None
            for path in tests:
                value = sum(weights[x] for x in path)
                if 2*g*value < wsum:
                    failed = path
                    break
            if failed is None:
                return g, weights, wsum, attempts
            attempts += 1
            for x in failed:
                weights[x] *= 2
            wsum += value
        g *= 2
    raise AssertionError("doubling did not terminate")


def grid(parent, widths, modulus):
    """Minimize the number hit by a common integer residue in two tries."""
    intervals = []
    changes = {0:0}
    for i, p in enumerate(parent):
        x = intervals[p][1] if p >= 0 else 0
        y = x + widths[i]
        intervals.append((x,y))
        if y-x >= modulus:
            continue
        a,b = x%modulus, y%modulus
        changes[a] = changes.get(a,0)+1
        changes[b] = changes.get(b,0)-1

    def hit(a,b,h):
        return (h-a)%modulus < b-a

    best = total = sum(hit(a,b,0) for a,b in intervals)
    residue = 0
    for k in sorted(changes):
        if k:
            total += changes[k]
            if total < best:
                best = total
                residue = k
    indices = {i for i,(a,b) in enumerate(intervals) if hit(a,b,residue)}
    assert len(indices) == best
    assert best*modulus <= sum(widths)
    return indices


def solve(rows, gap):
    rows, entries, parent, tests = prepare(rows,gap)
    if not entries:
        return Cover(set(),{r:(0,0) for r in rows},0,0,0,0)
    g, weights, wsum, attempts = approximate_weights(len(entries),tests)
    indices = grid(parent,[4*g*w for w in weights],wsum)
    assert all(any(x in indices for x in test) for test in tests)
    chosen = {entries[i] for i in indices}
    lengths = {}
    used = set()
    for r in rows:
        a = next((j for j in range(len(r),0,-1) if (0,r[:j]) in chosen),0)
        b = next((j for j in range(len(r),0,-1) if (1,r[-j:]) in chosen),0)
        if a:
            used.add((0,r[:a]))
        if b:
            used.add((1,r[-b:]))
        assert a+b+gap >= len(r)
        lengths[r] = a,b
    assert used <= chosen and len(chosen) <= 4*g
    return Cover(used,lengths,g,attempts,wsum,len(chosen))
