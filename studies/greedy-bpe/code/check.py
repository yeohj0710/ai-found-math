"""Small explicit checks of the binary family. No external modules."""
from collections import Counter
from itertools import permutations
from random import Random
from family import Family, choose, BITS, MARK, CELL, level_size


def counts(a, raw=True):
    out = Counter(zip(a, a[1:]))
    if raw:
        return out
    pos = 0
    while pos < len(a):
        end = pos+1
        while end < len(a) and a[end] == a[pos]:
            end += 1
        if end-pos > 1:
            out[a[pos], a[pos]] -= (end-pos-1)//2
        pos = end
    return out


def merge(a, x, y, z):
    out = []
    i = 0
    while i < len(a):
        if i+1 < len(a) and (a[i], a[i+1]) == (x, y):
            out.append(z)
            i += 2
        else:
            out.append(a[i])
            i += 1
    return out


def initial():
    codes = [tuple(map(int, s)) for s in BITS]
    mark = tuple(map(int, MARK))
    rules = [(0, 1), (0, 2), (3, 1), (2, 1), (0, 3), (0, 4), (4, 1), (5, 1)]
    for perm in permutations(range(4, 8)):
        u, v = codes, mark
        tail = set(rules[4:])
        for step, i in enumerate((*range(4), *perm)):
            sc = Counter()
            for a in u:
                for e, n in counts(a).items():
                    sc[e] += 4*n
            for a, x in enumerate(u):
                for b, y in enumerate(u):
                    if (a < 4) != (b < 4):
                        sc[x[-1], y[0]] += 1
            winners = {e for e, n in sc.items() if n == max(sc.values())}
            target = [{(0, 1), (1, 0)}, {(0, 2), (2, 1)}, {(3, 1)}, {(2, 1)}]
            assert winners == (target[step] if step < 4 else tail)
            assert max(sc.values()) == [32, 20, 12, 8, 4, 4, 4, 4][step]
            x, y = rules[i]
            tail.discard((x, y))
            u = [merge(s, x, y, i+2) for s in u]
            v = merge(v, x, y, i+2)
        assert u == [[i] for i in range(2, 10)]
        assert v in ([0, 6, 0, 7, 1, 1], [0, 6, 0, 0, 8, 1])
    print("Bootstrap orders checked:", 24)


def cell():
    a = list(CELL)
    assert counts(a).most_common(1) == [((0, 1), 3)]
    b = merge(a, 0, 1, 4)
    for x, y, u, v in ((2, 3, 5, 2), (3, 2, 2, 5)):
        assert {k for k, t in counts(b).items() if t > 1} == {(2, 3), (3, 2)}
        c = merge(b, x, y, 5)
        assert counts(c)[u, v] == 2
        d = merge(c, u, v, 6)
        assert d == [4, 6, 1, 3, 4, 3, 0, 6, 4]
        assert max(counts(d).values()) == 1
    for i, (x, y) in enumerate(((2, 3), (4, 2), (1, 3), (0, 1), (6, 0))):
        assert counts(a)[x, y] == 2
        a = merge(a, x, y, i+4)
    assert a == [7, 5, 8, 8, 5, 7]
    print("Greedy cell branches and full comparator checked")


def project(f):
    """Count upper-level offsets directly, without emitting the bits."""
    left = Counter()
    right = Counter()
    bottom = Counter()
    first, prev = None, None
    for x in f.main():
        a, b = f.children(f.h, x)
        if first is None:
            first = a
        if prev is not None:
            right[prev, a] += 1
            bottom[f.children(f.h-1, prev)[1], f.children(f.h-1, a)[0]] += 1
        bottom[f.children(f.h-1, a)[1], f.children(f.h-1, b)[0]] += 1
        left[a, b] += 1
        prev = b
    right[prev, first] += 1
    bottom[f.children(f.h-1, prev)[1], f.children(f.h-1, first)[0]] += 1
    assert len(left) == f.Q and set(left.values()) == {4*f.s}
    assert max(right.values()) <= 4*f.s
    assert len(bottom) == f.r*2 and len(set(bottom.values())) == 1
    hist = Counter()
    for x in range(f.Q):
        a, b = f.children(f.h, x)
        hist[f.children(f.h-1, a)[1], f.children(f.h-1, b)[0]] += 1
    assert len(hist) == f.r*2 and len(set(hist.values())) == 1
    print("Top incidences:", f.q, f.p, f.s, sum(left.values()))


class Scanner:
    def __init__(self, data):
        self.text = data
        self.rules = {}
        self.id = {0: '0', 1: '1'}

    def apply(self, x, y):
        assert (x, y) not in self.rules
        z = len(self.rules)+2
        self.id[z] = self.id[x]+self.id[y]
        self.rules[x, y] = z
        v = merge(self.text, x, y, z)
        assert len(v) < len(self.text)
        self.text = v
        return z

    def apply_bits(self, a, b):
        look = {s: x for x, s in self.id.items()}
        return self.apply(look[a], look[b])


def small_greedy(f, repeats, mode, seed, tail=0, budget=None):
    rng = Random(seed)
    s = Scanner(f.word()*repeats + [1]*tail)
    codebook = {f.expand(f.h, i) for i in range(f.Q)}
    for j in range(budget or f.pre+3*f.m):
        raw = mode == "raw" or (mode == "switch" and rng.randrange(2))
        freq = counts(s.text, raw)
        maxfreq = max(freq.values())
        choices = [a for a, t in freq.items() if t == maxfreq]
        s.apply(*rng.choice(choices))
        if j == f.pre-1 and not tail:
            assert len(s.text) == (16*f.m+2*f.Q+1)*repeats
            assert set(s.id[x] for x in s.text) == codebook | {MARK}
    if budget is None:
        assert len(s.text) == repeats*(9*f.m+2*f.Q+1)
        assert max(counts(s.text).values()) == repeats
    else:
        assert len(s.text) > 1
    print("Full greedy:", mode, seed, "steps", len(s.rules), "tokens", len(s.text))


def small_comparator(f, repeats, tail):
    s = Scanner(f.word()*repeats + [1]*tail)
    for a, b in (("0", "1"), ("0", "01"), ("001", "1"), ("01", "1"),
                 ("0011", "1"), ("0", "001"), ("0", "0011"), ("011", "1")):
        s.apply_bits(a, b)
    # The contraction of 41 before 04 leaves the delimiter 060081.
    for a, b in (("0", "0001"), ("00001", "0"), ("000010", "0"),
                 ("0000100", "00111"), ("000010000111", "1")):
        s.apply_bits(a, b)
    for j in range(1, f.h+1):
        size = f.Q if j == f.h else level_size(j)
        for x in range(size):
            a, b = f.children(j, x)
            s.apply_bits(f.expand(j-1, a), f.expand(j-1, b))
    assert len(s.rules) == f.pre
    lookup = {v: k for k, v in s.id.items()}
    ids = [lookup[f.expand(f.h, x)] for x in range(f.Q)]
    for indices in f.cells():
        a, b, c, d = (ids[x] for x in indices)
        e = s.apply(c, d)
        s.apply(e, c)
        g = s.apply(b, d)
        s.apply(a, b)
        s.apply(g, a)
    assert len(s.text) == (6*f.m+2*f.Q+1)*repeats + tail
    for _ in range(6*f.m+2*f.Q):
        s.apply(*s.text[:2])
    assert len(s.rules) == f.pre+11*f.m+2*f.Q
    assert len(set(s.text[:repeats])) == 1
    assert s.text[repeats:] == [1]*tail
    for _ in range(repeats.bit_length()-1):
        s.apply(*s.text[:2])
    assert repeats.bit_count() == 1
    while len(s.text) > 2:
        s.apply(*s.text[1:3])
    if tail:
        s.apply(*s.text)
    assert len(s.text) == 1
    print("Full comparator:", repeats, tail, "steps", len(s.rules), "tokens", len(s.text))
    return len(s.rules)


def arithmetic():
    cases = 0
    for j in range(36, 1800):
        for k in (1 << j, (23 << (j-4))-1, 23 << (j-4)):
            f = Family(*choose(k))
            assert 1150*f.m <= 100*k < 1151*f.m
            assert f.pre+2*f.Q <= 16*f.p <= f.m//1000
            assert f.P <= 100*f.m*f.L
            cases += 1
    print("Budget calculations checked:", cases)


if __name__ == "__main__":
    assert __debug__, "Run without optimization."
    initial()
    cell()
    # The two small incidence tests use the same formulas below the conservative
    # threshold on q. The second one also meets the stated smaller-alphabet ratios.
    project(Family(3, 256, 17))
    project(Family(4, 1024, 64))
    arithmetic()
    small = Family(2, 16, 4)
    for seed, mode in enumerate(("raw", "disjoint", "switch")):
        small_greedy(small, 2, mode, seed)
    budget = small_comparator(small, 2, 7)
    small_greedy(small, 2, "switch", 33, 7, budget)
