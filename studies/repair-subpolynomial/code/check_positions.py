"""Local examples for protected cuts, long-factor transfer and substring simulation."""
from bisect import bisect_left, bisect_right
from itertools import product
from random import Random
from check import first

if not __debug__:
    raise RuntimeError("Use Python without -O.")


def protection(reverse):
    """Greedy chain with many rare cuts opposite one long token."""
    m, f = 25, 600
    core = tuple(range(m+1))
    parts = [core]*f + [core[:i+1] for i in range(1, m)] + [core[1:]]
    w = []
    for sep, part in enumerate(parts, 2000):
        base = len(w)
        w.extend(part[::-1] if reverse else part)
        w.append(sep)
    row = first(w)
    previous = 0
    for i in range(1, m+1):
        pair = (i, previous) if reverse else (previous, i)
        assert row.raw[pair] == row.dis[pair] == row.peak == f+m-i
        assert max(row.raw.values()) == row.peak
        previous = 1000+i
        row = row.merge(pair, previous)
    assert row.x[0] == previous
    assert row.inside(0, m+1) == ()
    retained = row.inside(base, base+m)
    assert len(retained) == 24
    assert all(row.multiplicity[y] == 1 for y in retained)
    assert row.peak == 1
    return len(retained)


def covering(w, d):
    """Test a separated subset of first starts and the distinct extensions."""
    starts = set()
    for length in range(d, 6*d+1):
        seen = set()
        for i in range(len(w)-length+1):
            word = w[i:i+length]
            if word not in seen:
                starts.add(i)
                seen.add(word)
    points = []
    for i in sorted(starts):
        if not points or i-points[-1] >= d:
            points.append(i)
    assert all(any(abs(i-p) < d for p in points) for i in starts)
    shifted = set()
    for p in points:
        if min(p, len(w)-p) < 8*d:
            continue
        for j in range(d):
            item = w[p-j:p-j+8*d]
            assert len(item) == 8*d and item not in shifted
            shifted.add(item)
    assert len(points)*d <= len(shifted)+18*d
    return len(shifted)


def covers():
    count = extensions = 0
    for n in range(1, 11):
        for tail in product(range(2), repeat=n-1):
            w = bytes((0,)+tail)
            for d in (1, 2, 4, 8):
                extensions += covering(w, d)
                count += 1
    rng = Random(314)
    for period in (1, 2, 5, 17, 61, 127, 256):
        for _ in range(4):
            w = (bytes(rng.randrange(5) for _ in range(period))*256)[:256]
            for d in (1, 2, 4, 8, 16):
                extensions += covering(w, d)
                count += 1
    return count, extensions


def placement(q, kind, tdelta, context):
    """Use small q to exercise the placement lemma separately from its threshold."""
    nr, width = 2**16, 32
    h = 1+(nr*width-1).bit_length()
    i = 20*h*q+1
    assert 2*i < nr
    radius = 4*(h+2)*q
    # A sorted sequence of cut coordinates, indexed from one. An artificial
    # run has width 32. The number of marks assigned to it is at most h+2.
    if kind == 0:
        y = [-1]+[width*k+tdelta for k in range(1, 2*i+1)]
    elif kind == 1:
        y = [-1]+[width*(k//(h+2)) + k%(h+2) for k in range(1, 2*i+1)]
    else:
        y = [-1]+[width*(k+sum(2**(j+1)*radius for j in range(3)
                         if k > i+radius+4*q*j))+tdelta for k in range(1, 2*i+1)]
    left = y[i-radius]//width
    if context == 0:
        offset = 1
    elif context == 1:
        offset = nr-1-y[-1]//width
    else:
        offset = nr//2-left
    y = [-1]+[a+offset*width for a in y[1:]]
    assert 0 < y[1] < y[-1] < nr*width
    run = [a//width for a in y]
    assert all(run[k] < run[k+h+2] for k in range(1, len(y)-h-2))

    def span(t):
        return run[i+t]-run[i-t]+1

    t = next(t for t in range(radius, radius+4*q*h, 4*q)
             if span(t+4*q) <= 2*span(t))
    assert span(t) >= 8*q
    d = 1 << (span(t).bit_length()-1)
    w = d//4
    a, b = run[i-t-4*q], run[i+t+4*q]+1
    assert 0 <= a < b <= nr and b-a < 4*d
    # A periodic word gives genuinely different offsets at the first occurrence.
    period = 7+tdelta
    source = (bytes(range(period))*(nr//period+1))[:nr]
    tests = []
    if a <= d or b+d >= nr:
        lo = 0 if a <= d else max(0, nr-6*d)
        hi = min(nr, lo+6*d)
        tests.append((lo, hi))
    else:
        start, stop = a-d, b+d
        loc = source.find(source[start:stop])
        assert 0 <= loc <= start
        for shift in (0, 1, d//3, w-1, d):
            anchor = loc+shift
            assert 0 <= anchor <= nr
            first_grid = loc+(anchor-loc) % w
            last_grid = loc+stop-start-(loc+stop-start-anchor) % w
            lo, hi = first_grid-loc+start, last_grid-loc+start
            assert source[lo:hi] == source[first_grid:last_grid]
            tests.append((lo, hi))
    total = exact = 0
    for lo, hi in tests:
        assert lo <= a and hi >= b
        found = False
        for x in range((lo+w)*width, hi*width, w*width):
            if not y[i-t] < x < y[i+t]:
                continue
            found = True
            e = bisect_left(y, x)-1-i
            v = (e//q)*q
            assert -t <= v <= e < min(v+q, t)
            ml, mr = t+3*q+v, t+3*q-v
            left_count = bisect_left(y, x)-bisect_left(y, lo*width)
            right_count = bisect_right(y, hi*width)-bisect_right(y, x)
            assert left_count >= ml >= 3*q and right_count >= mr >= 3*q
            assert 4*(e+1) < 3*ml and 4*(q-e) < 3*mr
            exact += int(y[i+e+1] == x)
            total += 1
        assert found
    return total, exact, (t-radius)//(4*q)


def placements():
    trials = total = exact = jumps = 0
    for q, kind, delta, side in product((1, 2, 3, 5, 7, 11), range(3), (0, 1, 13, 31), range(3)):
        a, b, c = placement(q, kind, delta, side)
        trials += 1
        total += a
        exact += b
        jumps += int(c > 0)
    assert 0 < exact < total and jumps
    return trials, total, exact, jumps


def replace(word, piece, fresh):
    """Direct left scan, not using any pair functions."""
    result, i, count = [], 0, 0
    while i < len(word):
        if word[i:i+len(piece)] == piece:
            result.append(fresh)
            i += len(piece)
            count += 1
        else:
            result.append(word[i])
            i += 1
    return tuple(result), count


def simulate(word, target, v):
    a = first(word)
    p = next((i for i in range(len(target)-1) if target[i] != target[i+1]), 0)
    fresh = max(word)+1
    while len(target) > 1:
        pair = target[p:p+2]
        assert a.peak == a.dis[pair] == v
        a = a.merge(pair, fresh)
        target = target[:p]+(fresh,)+target[p+2:]
        p = max(0, p-1)
        fresh += 1
    return tuple(max(word)+1 if x == fresh-1 else x for x in a.x)


def substrings():
    count = 0
    for n in range(2, 11):
        for rest in product(range(2), repeat=n-1):
            w = (0,)+rest
            v = first(w).peak
            if v < 2:
                continue
            pieces = {w[i:j] for i in range(n) for j in range(i+2, n+1)}
            for piece in sorted(pieces):
                remaining, actual = replace(w, piece, max(w)+1)
                assert actual <= v
                if actual == v:
                    assert remaining == simulate(w, piece, v)
                    count += 1
    return count


if __name__ == '__main__':
    print('rare interior cuts in two chains:', protection(False)+protection(True))
    print('cover tests and distinct extensions:', *covers())
    print('placements, centers, coincidences, enlarged radii:', *placements())
    print('maximum-frequency substring choices:', substrings())
