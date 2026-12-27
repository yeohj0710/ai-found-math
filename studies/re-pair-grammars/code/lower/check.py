"""Independent finite checks for the shift family and the binary simulation."""

from collections import Counter
from itertools import permutations, product
from random import Random
import waves
import singleton


CODES = ('01', '001', '0011', '011', '0001', '00011', '00111', '0111')
DELIM = '0000100001111'


def merge(seq, pair, new):
    out = []
    a, b = pair
    for c in seq:
        if c == b and out and out[-1] == a:
            out[-1] = new
        else:
            out.append(c)
    return out


def frequencies(seq, raw):
    if raw:
        return Counter(zip(seq, seq[1:]))
    result = Counter()
    same = 0
    prev = None
    for item in seq:
        same = same+1 if prev == item else 1
        if prev is not None and (same == 1 or same % 2 == 0):
            result[prev, item] += 1
        prev = item
    return result


def cyclic_state(parts):
    result = Counter()
    for i, left in enumerate(parts):
        for pair, freq in frequencies(left, True).items():
            result[pair] += freq*4
        for j, right in enumerate(parts):
            if (i < 4) != (j < 4):
                result[left[-1], right[0]] += 1
    return result


def check_table():
    parts = [list(map(int, code)) for code in CODES]
    delim = list(map(int, DELIM))
    for new, pair, score, top in [
            (2, (0, 1), 32, {(0, 1), (1, 0)}),
            (3, (0, 2), 20, {(0, 2), (2, 1)}),
            (4, (3, 1), 12, {(3, 1)}),
            (5, (2, 1), 8, {(2, 1)})]:
        f = cyclic_state(parts)
        assert max(f.values()) == score
        assert {p for p, v in f.items() if v == score} == top
        parts = [merge(w, pair, new) for w in parts]
        delim = merge(delim, pair, new)
    assert delim == [0, 0, 3, 0, 0, 4, 1, 1]
    rest = {(0, 3): 6, (0, 4): 7, (4, 1): 8, (5, 1): 9}
    sep = set()
    for order in permutations(rest):
        u, z = parts, delim
        for i, pair in enumerate(order):
            f = cyclic_state(u)
            assert max(f.values()) == 4
            assert {p for p, v in f.items() if v == 4} == set(order[i:])
            u = [merge(w, pair, rest[pair]) for w in u]
            z = merge(z, pair, rest[pair])
        assert u == [[j] for j in range(2, 10)]
        sep.add(tuple(z))
    assert sep == {(0, 6, 0, 7, 1, 1), (0, 6, 0, 0, 8, 1)}
    print('Cyclic table and 24 formal finishing orders passed.')


def check_bits(B, E, padding, mode):
    labels = [l+r for l in CODES[:4] for r in CODES[4:]]
    data = [7, 2, 4, 9]
    bits = ('0'*padding + ''.join((DELIM+label*B)*E for label in labels)
            + ''.join(labels[i] for i in data))
    seq = list(map(int, bits))
    spelling = {0: '0', 1: '1'}
    for step in range(24):
        f = frequencies(seq, mode == 'raw' or (mode == 'switch' and step % 2 == 0))
        score = max(f.values())
        best = [p for p, s in f.items() if s == score]
        values = {spelling[a]+spelling[b] for a, b in best}
        if step < 4:
            assert values == {CODES[step]}
        else:
            assert values <= set(CODES[4:] if step < 8 else labels)
        pair = best[-1]
        fresh = step+2
        spelling[fresh] = spelling[pair[0]]+spelling[pair[1]]
        seq = merge(seq, pair, fresh)
    assert [spelling[i] for i in seq[-len(data):]] == [labels[i] for i in data]
    assert len({spelling[i] for i in range(10, 26)}) == 16
    print(f'Bit scan ({mode}), {len(bits)} input bits, suffix recovered.')


def check_layer(n, T, seed):
    rng = Random(seed)
    r = n//3
    z = n-2*r
    pairs = [(i, r+(i+e) % r) for i in range(r) for e in range(4)]
    records = [(2*r+(a+f) % z, a, b) for a, b in pairs for f in range(6)]
    spare = pairs[-1]
    data = [rng.choice(pairs[:-1]) for _ in range(40)]
    seq = [token for rec in records for token in rec*T] + [x for pair in data for x in pair]
    owner = {}
    for k in range(len(pairs)):
        f = frequencies(seq, rng.choice((True, False)))
        best = [p for p, v in f.items() if v == max(f.values())]
        assert all(p in pairs and p not in owner for p in best)
        pair = rng.choice(best)
        owner[pair] = n+k
        seq = merge(seq, pair, n+k)
    cut = len(seq)-len(data)
    assert seq[cut:] == [owner[p] for p in data]
    assert seq[cut-1] == owner[spare]
    assert frequencies(seq, True)[seq[cut-1], seq[cut]] == 1
    print(f'Alphabet {n} to {len(pairs)} with {len(records)} guarded blocks passed.')


def check_budget():
    tested = 0
    for n in range(1, 10):
        for word in product(range(2), repeat=n):
            seq = list(word)
            fresh = 2
            while len(seq) > 1:
                counts = frequencies(seq, True)
                old = len(seq)
                if 2*sum(v for (a, b), v in counts.items() if a == b) >= old-1:
                    group = [p for p in counts if p[0] == p[1]]
                else:
                    symbols = sorted(set(seq))

                    def options():
                        for flags in product((0, 1), repeat=len(symbols)):
                            side = dict(zip(symbols, flags))
                            yield [p for p in counts if side[p[0]] < side[p[1]]]

                    group = max(options(), key=lambda g: sum(counts[p] for p in g))
                for pair in group:
                    shorter = merge(seq, pair, fresh)
                    fresh += 1
                    assert len(shorter) < len(seq)
                    seq = shorter
                assert 8*(len(seq)-1) <= 7*(old-1)
            tested += 1
    print(f'Round shrinkage checked on {tested} nonempty binary words.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    waves.check_parameters()
    waves.check_full_paths()
    waves.check_wave(K=6, d=4, last=6, copies=3)
    check_table()
    for mode, padding in [('raw', 0), ('disjoint', 37), ('switch', 13)]:
        check_bits(B=128, E=8, padding=padding, mode=mode)
    for i, n in enumerate((16, 20, 24, 32, 40)):
        check_layer(n=n, T=24, seed=104+i)
    check_budget()
    singleton.check()
    print('All checks passed.')
