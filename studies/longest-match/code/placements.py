"""Finite checks for maximum disjoint placements in LongestMatch."""
from argparse import ArgumentParser
from collections import Counter, deque
from itertools import groupby
from math import comb, isqrt
from random import Random

import check


def inventory(grammar):
    """No run passes through a variable, a different letter or a rule end."""
    lists = [[], []]
    for row in grammar:
        for key, seq in groupby(row):
            if key >= 0:
                lists[key].append(len(list(seq)))
    return tuple(tuple(sorted(L, reverse=True)) for L in lists)


def power(sizes):
    h, t = (sizes + (0, 0))[:2]
    return max(h // 2, t)


def distribution(sizes):
    # Multiplicities count actual position choices, even for the same output.
    h = sizes[0]
    length = power(sizes)
    assert length >= 2
    rest = tuple(a for a in sizes[1:] if a < length)
    use = sum(a // length for a in sizes)
    left = h % length
    tail = (length,) + rest
    out = Counter()
    if h // length == 2:
        assert left in (0, 1)
        out[tail + (1,) * left] = 1 if not left else 3
    else:
        for x in range(left + 1):
            extra = tuple(t for t in (x, left - x) if t)
            out[tuple(sorted(tail + extra, reverse=True))] += 1
    return use, out


def literal(max_n):
    counts = Counter()

    def walk(grammar, seen, text):
        if grammar in seen:
            return
        seen.add(grammar)
        counts["states"] += 1
        assert check.expand(grammar) == text
        pair = inventory(grammar)
        length = max(map(power, pair))
        options = check.longest(grammar)
        expect = {(i,) * length for i in (0, 1)
                  if length >= 2 and power(pair[i]) == length}
        assert set(options) == expect
        for word, sites in options.items():
            letter = word[0]
            use, pred = distribution(pair[letter])
            actual = Counter()
            families = list(check.choices(sites, length, None))
            assert max(map(len, families)) == use
            for chosen in families:
                if len(chosen) < use:
                    continue
                counts["max families"] += 1
                nxt = check.step(grammar, word, chosen)
                new = inventory(nxt)
                assert new[1-letter] == pair[1-letter]
                actual[new[letter]] += 1
                assert sum(map(len, new)) <= sum(map(len, pair)) + 3 - use
                walk(nxt, seen, text)
            assert actual == pred
            counts["distributions"] += 1
            counts["ambiguous splits"] += int(len(pred) > 1)

    for n in range(3, max_n + 1):
        for u in range(1, n - 1):
            for v in range(1, n - u):
                text = (0,) * u + (1,) * v + (0,) * (n - u - v)
                counts["words"] += 1
                walk((text,), set(), text)
    assert counts["words"] == comb(max_n, 3)
    assert counts["ambiguous splits"]
    return dict(counts)


def schedule(m):
    h = [1] * (2 * m + 3)
    h[m + 1] = 3
    for i in range(m, 0, -1):
        h[i] = h[i + 1] + h[2 * i + 1] + h[2 * i + 2]
    return h


def small_schedule(m, v):
    h = schedule(m)
    text = (0,) * h[1] + (1,) * v + (0,) * h[2]
    grammar = (text,)
    i = 1
    while i <= m:
        options = check.longest(grammar)
        word = min(options)
        sites = options[word]
        length = len(word)
        if word[0] == 0:
            assert inventory(grammar)[0] == tuple(h[i:2*i + 1])
            assert length == h[i + 1] and len(sites) == h[i] - length + 2
            # The two contributing runs have contiguous lists of starts.
            groups = []
            for a, b in sites:
                if not groups or (a, b - 1) != groups[-1][-1]:
                    groups.append([])
                groups[-1].append((a, b))
            assert len(groups) == 2 and min(map(len, groups)) == 1
            which = [z[0] if len(z) == 1 else z[h[2*i + 1]] for z in groups]
            i += 1
        else:
            which = []
            for site in sites:
                if not which or check.applies((which[-1], site), length):
                    which.append(site)
        assert len(which) == sum(z // length for z in inventory(grammar)[word[0]])
        assert check.applies(which, length)
        grammar = check.step(grammar, word, which)
        assert check.expand(grammar) == text
    assert inventory(grammar)[0] == tuple(h[m+1:])
    return len(text), len(grammar)-1


def large_schedule(m):
    # Direct queue simulation on exact integers, without expanding the input.
    h = schedule(m)
    n = h[1] + h[2] + 1
    K = isqrt((n * n).bit_length() - 1)  # K = ceil(sqrt(2 log2 n)), as in the paper
    K += (1 << (K * K)) < n * n
    bucket = [1 << (1 + (K*(K+1) - i*(i+1))//2) for i in range(K + 1)]
    queue = deque(h[1:3])
    i = 1
    for level, (top, base) in enumerate(zip(bucket, bucket[1:]), 1):
        assert queue[0] < top
        p = sum(x >= 2 for x in queue)
        births = steps = drop = 0
        start = queue[0]
        while i <= m and queue[0] >= base:
            a = queue.popleft()
            assert a == h[i] and queue[0] == h[i + 1]
            assert queue[0] < a < 2 * queue[0]
            x = h[2*i + 1]
            y = a - queue[0] - x
            assert queue[-1] >= x >= y == h[2*i + 2] >= 1
            queue.extend((x, y))
            births += (x >= base) + (y >= base)
            drop += x + y
            steps += 1
            i += 1
        assert drop == start - queue[0] <= top
        assert births <= 1 << level and steps <= p + births
        assert sum(x >= 2 for x in queue) <= 2*p + (1 << level)
    assert i == m + 1 and list(queue) == h[m+1:]
    return n.bit_length()


def apart(a, b, den):
    # Closest power on each side suffices for the relative comparison.
    if a < b:
        a, b = b, a
    k = a.bit_length() - b.bit_length()
    for shift in range(max(0, k-1), k+2):
        scaled = b << shift
        if abs(a - scaled) * den < max(a, scaled):
            return False
    return True


def prefix(s, rng, extra):
    # The sampled split chooses a start uniformly. It is never redrawn.
    n = (1 << (25 * s * s)) + extra
    N = n // 6
    M = 1 << s
    den = M**4
    delta_den = 2 * den**2
    A = 3*N
    assert (A // (delta_den ** s)) > 100 * den**2
    runs = [(A, A, 0), (2*N, 2*N, 0)]
    cuts = half = 0
    level = 1
    last = 2
    while cuts < M - 1:
        runs.sort(reverse=True)
        h, old, exponent = runs[0]
        t = runs[1][0]
        assert h == old >> exponent
        assert h * delta_den**s >= A and runs[-1][0] * delta_den >= h
        assert min(h-t, abs(h-2*t)) * 2 * den >= h
        if h >= 2*t:
            assert h // 2 > t
            runs[0] = (h // 2, old, exponent+1)
            half += 1
        else:
            G = h - t
            x = rng.randrange(G + 1)
            y = G - x
            if min(x, y) * den < G:
                return cuts, half, "small remainder at next split"
            if not apart(x, y, den):
                return cuts, half, "siblings close at next split"
            for _, z, _ in runs[1:]:
                if not apart(x, z, den) or not apart(y, z, den):
                    return cuts, half, "old and new close at next split"
            runs[0] = (x, x, 0)
            runs.append((y, y, 0))
            cuts += 1
        high = max(runs)[0]
        if high * delta_den**level < A:
            assert len(runs) >= 2 * last - 1
            last = len(runs)
            level += 1
    assert len(runs) == M + 1
    return cuts, half, "success"


def exclusion_counts(limit):
    tests = 0
    for den in (8, 19, 32):
        for G in range(den, limit+1):
            for k in range(-4, 5):
                a = 1 << max(0, -k)
                b = 1 << max(0, k)
                for old in (None, 1, G//3, G, 2*G, 10*G):
                    bad = 0
                    for x in range(G + 1):
                        left = a*x
                        other = b*(old if old is not None else G-x)
                        if abs(left-other)*den < max(left, other):
                            bad += 1
                    assert bad * den <= 5 * (G + 1)
                    tests += 1
    return tests


def main():
    parser = ArgumentParser()
    parser.add_argument("--extended", action="store_true")
    extended = parser.parse_args().extended
    if not __debug__:
        raise SystemExit("Enable assertions")
    print("Literal grammar enumeration")
    print(literal(15 if extended else 12))
    tiny = [(6, 69), (8, 9), (10, 83)] if extended else [(5, 3), (7, 71)]
    print("Literal schedules, total length and moves to the checkpoint")
    print([small_schedule(m, v) for m, v in tiny])
    # Negative control. At m=3, below the hypotheses, the first split is illegal.
    bad = schedule(3)
    assert bad[1:3] == [15, 7] and bad[1] >= 2*bad[2]
    print("Negative control at m=3 rejected")
    sizes = ([31, 99, 274, 3771, 61651] if extended
             else [30, 173, 1024, 9861])
    print("Queue schedule, number of splits and input bit length")
    print([(m, large_schedule(m)) for m in sizes])
    seed = 59317 if extended else 7123
    rng = Random(seed)
    print("Gap and scale tests", exclusion_counts(128 if extended else 59))
    print("Seed", seed, "and sampled prefixes, successful splits, halvings and result")
    trials = [3, 5, 7, 8, 9, 10] if extended else [3, 4, 6, 8]
    print([(s, prefix(s, rng, rng.randrange(500))) for s in trials])


if __name__ == "__main__":
    main()
