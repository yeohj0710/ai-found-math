"""Construct batches and check the prescribed scans on short representatives.

The record generator suppresses translations of the second vertex coordinate.
Every listed record stands for W translated records, each with private guards.
"""
from collections import Counter
from functools import lru_cache
from itertools import chain, product


def degree(d, h, last):
    b = d - 1 - h
    return last * 3 ** (b // 2) * 2 ** (b % 2)


def routes(m, f, o, copies):
    """Associate a fixed list to each shift and each half. Use opposite
    parity on the older connections. Weight shares here have denominator 15.
    """
    assert (f, o) in ((m, m), (m // 2, 3 * m // 2))
    assert min(f, o) >= 2 * copies and not ((m | f | o) % 2)
    assert (copies * m) % f == (copies * 2 * m) % o == 0
    usage = Counter()
    for fresh, offset, size, weight in (
        (True, m, f, 10 if f == m else 6),
        (False, m + f, o, 5 if f == m else 9),
    ):
        for s in range(m):
            for half in (range(1) if fresh else range(2)):
                req = s // 2 if fresh else (s // 2) * 2 + half
                selected = set()
                for k in range(copies):
                    t = offset + (s % 2 if fresh else 1 - s % 2)
                    t += 2 * ((req * copies + k) % (size // 2))
                    assert t not in selected
                    selected.add(t)
                    usage[t] += 1
                    for side in ((0, 1) if fresh else (half,)):
                        yield s, t, fresh, side, weight
    assert all(usage[t] == copies * m // f for t in range(m, m + f))
    assert all(usage[t] == copies * 2 * m // o for t in range(m + f, m + f + o))


# A token lists its starting vertex (i,x), the shift (-1 for a pure token),
# total width p, and left width r.
def pure(i, x, p):
    return i, x, -1, p, p


def edge_inputs(i, s, r, p, kind, x=0, width=None):
    if kind == 'D':
        return (pure(i, x, p),) * 2
    y = (x + s) % width if width else x + s
    u, v = pure(i, x, p), pure(i + 1, y, p)
    b = i, x, s, p, r
    return {'L': (u, b), 'R': (b, v), 'M': (u, v)}[kind]


@lru_cache(maxsize=65536)
def base(t, width):
    i, x, s, p, r = t
    return (pure(i, x, 1),) * r + (pure(i+1, (x+s) % width, 1),) * (p-r)


def spell(tiles, width):
    return tuple(chain.from_iterable(base(t, width) for t in tiles))


def normalized(a, b, width):
    i, x, s, p, r = a
    j, y, t, q, z = b
    return (i, 0, s, p, r), (j, (y-x) % width, t, q, z)


def schedule_pair(a, b, m, p, width):
    i, x, s, u, r = a
    j, y, t, v, z = b
    if u != p or v != p:
        return None
    if a == b and s == -1:
        return 4*i, pure(i, x, 2*p)
    if s == -1 and 0 <= t < m and (i, x) == (j, y):
        return 4*i+1, (i, x, t, 2*p, p+z)
    if 0 <= s < m and t == -1 and (j, y) == (i+1, (x+s) % width):
        return 4*i+2, (i, x, s, 2*p, r)
    k = (y-x) % width
    if s == t == -1 and j == i+1 and k < m:
        return 4*i+3, (i, x, k, 2*p, p)
    return None


def step(word, m, p, width, seen=None):
    """Run the four groups per layer. At a fixed level all outputs have
    doubled width and cannot be consumed until the next level.
    """
    candidates = []
    for pos, (a, b) in enumerate(zip(word, word[1:])):
        pair = schedule_pair(a, b, m, p, width)
        if pair:
            group, out = pair
            candidates.append((group, pos, out))
    val = list(word)
    for group, pos, out in sorted(candidates):
        a, b = val[pos:pos+2]
        if not a or not b or a[3] != p or b[3] != p:
            continue
        if seen is not None:
            assert normalized(a, b, width) not in seen
        val[pos], val[pos+1] = out, None
    return tuple(t for t in val if t)


def targets(K, m, p):
    for i in range(K+1):
        yield edge_inputs(i, 0, 0, p, 'D'), 4*(K-i)+3
        if i < K:
            for s in range(m):
                yield edge_inputs(i, s, 0, p, 'M'), 4*(K-i)
                for r in range(1, p):
                    yield edge_inputs(i, s, r, p, 'L'), 4*(K-i)+2
                    yield edge_inputs(i, s, r, p, 'R'), 4*(K-i)+1


def records(d, h, K=None, last=96, copies=12, restricted=None):
    """Yield body, weight and route key. A production call uses K=4**d.
    The restricted mode only emits the first requested few routing choices.
    """
    if K is None:
        K = 4 ** d
    width, m, p = degree(d, 0, last), degree(d, h, last), 1 << h
    G = 180 << (64*d*(d-1-h))
    F = 1024*K*G
    if restricted is None:
        for ts, shift in targets(K, m, p):
            a, b = ts
            if any(t[2] >= 0 and t[4] != p//2 for t in ts):
                continue
            for _ in range(12):
                yield ts, (F+shift*G)//12, None
    if h < 2:
        return
    q = p//2
    f = degree(d, h-1, last) - m
    o = degree(d, h-2, last) - m - f
    for num, route in enumerate(routes(m, f, o, copies)):
        if restricted is not None and num not in restricted:
            continue
        s, t, fresh, half, weight = route
        l = p if fresh else q
        for kind, j in product('LR', (0, 1)):
            for bit in range(-1, (4*K+3).bit_length()):
                count = (F if bit == -1 else G << bit) * weight // (15*copies)
                for r in range(1 + half*q, q + half*q):
                    body = []
                    x = 0
                    for i in range(j, K, 2):
                        shift = 4*(K-i) + (2 if kind == 'L' else 1)
                        site = edge_inputs(i, s, r, p, kind, x, width)
                        body.extend(tk for tk in site if tk[2] >= 0 or bit == -1
                                    or (shift >> bit) & 1)
                        x = (x+s) % width
                        if i+2 < K:
                            body.append((i+1, x, t, l, r % l))
                            x = (x+t) % width
                    yield tuple(body), count, (route, kind, j, bit)


def check_wave(K, d, last, copies):
    width = degree(d, 0, last)
    processed = set()
    total = 0
    for h in range(d):
        p, m = 1 << h, degree(d, h, last)
        G = 180 << (64*d*(d-1-h))
        F = 1024*K*G
        expected = {pair: F+v*G for pair, v in targets(K, m, p)}
        selected, extra = Counter(), Counter()
        cleaned = set()
        length = 0
        prev = None
        count = 0
        for body, weight, route in records(d, h, K, last, copies):
            count += 1
            assert weight*4 < F
            word = spell(body, width)
            if route:
                start, end = word[0], word[-1]
                middle = tuple(t for t in word if t not in (start, end))
                if prev == route:
                    assert middle == last_middle
                prev, last_middle = route, middle
            length += (len(word)+2) * width * weight
            for a in range(h):
                word = step(word, degree(d, a, last), 1 << a, width)
            assert word == body
            result = step(word, m, p, width, processed)
            pairs = {normalized(a, b, width) for a, b in zip(word, word[1:])}
            end_pairs = {normalized(a, b, width) for a, b in zip(result, result[1:])}
            assert not (processed & (pairs | end_pairs))
            assert len(pairs) == len(word)-1
            for pair in pairs | end_pairs:
                if pair in expected:
                    assert pair in pairs and pair not in end_pairs
                    selected[pair] += weight
                else:
                    extra[pair] += weight
            cleaned.update(end_pairs)
        assert selected == expected
        competitor = max(extra.values(), default=0)
        assert competitor*1000 <= 808*F
        assert length <= (1 << (24*d))*G
        total += length
        processed.update(cleaned)
        print(f'h={h}  translated record classes={count}  prescribed pair classes={len(expected)}'
              f'  largest competitor/F={competitor/F:.6f}')
    assert total <= 1 << (64*d*d)
    return total


def check_parameters():
    for d in range(4, 101):
        w = degree(d, 0, 96)
        assert w <= 1 << (d+7)
        for h in range(2, d):
            m = degree(d, h, 96)
            f = degree(d, h-1, 96)-m
            o = degree(d, h-2, 96)-m-f
            assert (f, o) in ((m, m), (m//2, 3*m//2))
            assert (12*m) % f == (24*m) % o == 0
    print('Degree identities and divisibility checked for 4 <= d <= 100.')


def check_full_paths():
    d = 4
    w = degree(d, 0, 96)
    counter = 0
    for h in (2, 3):
        m = degree(d, h, 96)
        both = {0, 24*m-1, 24*m, 48*m-1}
        for body, _, _ in records(d, h, restricted=both):
            word = spell(body, w)
            for a in range(h):
                word = step(word, degree(d, a, 96), 1 << a, w)
            assert word == body
            counter += 1
    print(f'Full K=256, W={w} sample with {counter} masked or unmasked paths.')


if __name__ == '__main__':
    check_parameters()
    check_full_paths()
    check_wave(6, 4, 6, 3)
