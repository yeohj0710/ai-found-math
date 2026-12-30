"""Small independent finite checks for selected local claims. Standard library only."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from itertools import product
from random import Random
from sys import argv

if not __debug__:
    raise RuntimeError("Use Python without -O.")

stats = Counter()


class Row:
    def __init__(self, symbols, cuts):
        self.x = tuple(symbols)
        self.c = tuple(cuts)
        assert len(self.x) + 1 == len(self.c)
        self.index = {c: i for i, c in enumerate(cuts)}
        self.raw = Counter(zip(self.x, self.x[1:]))
        self.dis = Counter()
        end = {}
        for i, p in enumerate(zip(self.x, self.x[1:])):
            if end.get(p, -1) <= i:
                self.dis[p] += 1
                end[p] = i + 2
        self.peak = max(self.dis.values(), default=0)
        self.multiplicity = {self.c[i]: self.raw[self.x[i-1:i+1]]
                             for i in range(1, len(self.x))}

    def merge(self, p, new):
        c, x, i = [0], [], 0
        while i < len(self.x):
            if self.x[i:i+2] == p:
                x.append(new)
                i += 2
            else:
                x.append(self.x[i])
                i += 1
            c.append(self.c[i])
        assert len(x) == len(self.x) - self.dis[p]
        return Row(x, c)

    def inside(self, l, r):
        return self.c[bisect_right(self.c, l):bisect_left(self.c, r)]

    def word(self, l, r):
        return self.x[self.index[l]:self.index[r]]


def legal(row, mode):
    if row.peak <= 1:
        return []
    if mode == "raw":
        return [p for p, c in row.raw.items() if c == max(row.raw.values())]
    if mode == "disjoint":
        return [p for p, c in row.dis.items() if c == row.peak]
    return [p for p, c in row.raw.items() if c >= row.peak]


def uniform(x):
    return x.count(x[0]) == len(x)


def epoch(rows, pairs, s, h, portal_limit=7):
    """Check every split, skipped-site property and compatible interval pair."""
    stats["epoch intervals"] += 1
    start, last = rows[s], rows[h]
    assert 2 * rows[h-1].peak > start.peak
    used, split, arcs = set(), set(), defaultdict(set)
    for t in range(s, h):
        x, z = rows[t], rows[t+1]
        p = pairs[t]
        for a in set(p):
            if a not in start.x:
                assert a not in used
                used.add(a)
        removed = set(x.c) - set(z.c)
        assert len(removed) == x.dis[p]
        types = {start.x[start.index[v]-1:start.index[v]+1] for v in removed}
        assert len(types) == 1
        a, b = types.pop()
        if a != b:
            assert (a, b) not in split
            split.add((a, b))
            if p[0] == p[1]:
                for i in range(1, len(x.x)):
                    if x.x[i-1:i+1] == p and x.c[i] not in removed:
                        assert x.c[i] in last.index
                        stats["blocked raw seams"] += 1
    for l, r in zip(last.c, last.c[1:]):
        w = start.word(l, r)
        assert all(not uniform(w[i:i+portal_limit+1])
                   for i in range(len(w)-portal_limit))
        for i, (a, b) in enumerate(zip(w, w[1:]), 1):
            if a != b:
                arcs[a, b].add((-i, len(w)-i))
    for group in arcs.values():
        for l, r in group:
            for a, b in group:
                if l < a and r < b:
                    assert b-a == r-l == 2*(a-l)
                    stats["half shifts"] += 1
                elif l <= a and b <= r and (a, b) != (l, r):
                    stats["proper inclusions"] += 1


def check_locks(rows, s, h, base_points=None):
    """Test the proof with the actual score drop, even on very short factors.

    A retained cut y, missing at h in an aligned copy, has two bracketing
    h cuts p and q. At s neither stretch from y to a bracket is constant.
    By the scan losing y in the other copy, either the first interval became
    constant, or a rare seam in one copy has to remain. Test whenever every
    scan in the range makes strictly more matches than the score drop.
    """
    a, b = rows[s], rows[h]
    min_matches = min(len(x.x)-len(z.x) for x, z in zip(rows[s:h], rows[s+1:h+1]))
    if base_points is None:
        base_points = b.c[1:-1]
    for y in base_points:
        if y not in b.multiplicity:
            continue
        i = b.index[y]
        p = next((p for p in reversed(b.c[:i]) if not uniform(a.word(p, y))), None)
        q = next((q for q in b.c[i+1:] if not uniform(a.word(y, q))), None)
        if p is None or q is None:
            continue
        w = a.word(p, q)
        for z in range(len(a.x)-len(w)+1):
            if a.x[z:z+len(w)] != w:
                continue
            shift = a.c[z]-p
            v = y+shift
            if v in b.index:
                continue
            t = next(t for t in range(s, h) if v not in rows[t+1].index)
            delta = a.peak - rows[t].peak
            if delta >= min_matches:
                continue
            stats["lock comparisons"] += 1
            if any(uniform(row.word(p, q)) for row in rows[s:t+1]):
                stats["constant escapes"] += 1
                continue
            found = []
            for d in (0, shift):
                freq = [b.multiplicity[u] for u in b.inside(p+d, q+d)]
                found.append(min(freq, default=delta+1) <= delta)
            assert any(found), (s, h, p, y, q, shift, delta, rows[0].x[:80])
            stats["both" if all(found) else "only A" if found[0] else "only B"] += 1


def paths(rows, pairs, s, h):
    """Rebuild the intermediate list. Try every witnessed pair in Lemma 2."""
    data = rows[s].x
    pre = first(data)
    delayed = []
    # A node is recorded by both endpoints and the label at its root.
    forest = set()
    for i in range(s, h):
        a, b = pairs[i]
        new, = set(rows[i+1].x) - set(rows[i].x)
        if a == b and a not in rows[s].x:
            delayed.append(((a, b), new))
        else:
            pre = pre.merge((a, b), new)
            for c, d, x in zip(pre.c, pre.c[1:], pre.x):
                if x == new:
                    forest.add((c, d, x))
    final = pre
    for p, label in delayed:
        final = final.merge(p, label)
    assert final.x == rows[h].x
    assert tuple(rows[s].c[t] for t in final.c) == rows[h].c
    stats["rebuilt lists"] += 1
    stats["deferred scans"] += len(delayed)
    seen = set()
    for i, j in zip(pre.c, pre.c[1:]):
        word = data[i:j]
        if word in seen or len(word) < 6:
            continue
        seen.add(word)
        for backwards in (False, True):
            key = "right" if backwards else "left"
            n = len(data)
            w = data[::-1] if backwards else data
            pos = {n-t for t in pre.c} if backwards else set(pre.c)
            nodes = {(n-b, n-a, x) for a, b, x in forest} if backwards else forest
            origin = n-j if backwards else i
            for l in range(origin+1, origin+len(word)-4):
                for z in range(l+5, origin+len(word)+1):
                    u = w[l:z]
                    by_cuts = {}
                    for end in pos:
                        start = end-len(u)
                        if start < 0 or w[start:end] != u:
                            continue
                        cuts = tuple(t for t in range(len(u)+1) if t+start in pos)
                        by_cuts[cuts] = start
                    for B, start in by_cuts.items():
                        q = B[0]
                        if q < 4 or q == len(u):
                            continue
                        for A in by_cuts:
                            if A[0] > q or A == B:
                                continue
                            stats[key + " path pairs"] += 1
                            a_count = 1 + sum(q < t < len(u) for t in A)
                            assert len(B)-1 <= 3*a_count, (A, B, u)
                            x = min(set(A).intersection(B))
                            if x == q:
                                continue
                            stats[key + " shifted paths"] += 1
                            for a, b, label in nodes:
                                if start+q <= a and b <= start+x:
                                    assert (a+l-start, b+l-start, label) in nodes


def contracted(w, plan):
    row = first(w)
    for i, p in enumerate(plan):
        if p in row.raw:
            row = row.merge(p, 1000+i)
    return row


def path_example(backwards):
    """A large outside token, a shorter one, and a missing common cut."""
    w = (0, 1, 2, 3, 4, 5, 6, 6, 6, 7, 8)
    steps = [(1, 2), (1000, 3), (1001, 4), (1002, 5), (1003, 6),
             (0, 1004), (6, 6), (1005, 1006), (1007, 7), (1008, 8)]
    parts = Counter({w: 80, w[1:]: 1, w[2:]: 1})
    if backwards:
        parts = Counter({p[::-1]: v for p, v in parts.items()})
        steps = [(b, a) for a, b in steps]
    # Fill shortfalls backwards. A filler is a single token after its scan.
    expansion = {i: (i,) for i in range(9)}
    for i, (a, b) in enumerate(steps):
        expansion[1000+i] = expansion[a] + expansion[b]
    for i in reversed(range(len(steps))):
        counts = Counter()
        for word, count in parts.items():
            c = contracted(word, steps[:i]).dis
            counts.update({p: t*count for p, t in c.items()})
        short = max(counts.values()) - counts[steps[i]]
        if short:
            parts[expansion[1000+i]] += short
    word = []
    for sep, v in enumerate(parts.elements(), 2000):
        word.extend(v+(sep,))
    rows = [first(word)]
    for i, p in enumerate(steps):
        assert rows[-1].dis[p] == rows[-1].peak
        rows.append(rows[-1].merge(p, 1000+i))
    assert 4*rows[-2].peak > 3*rows[0].peak
    if not backwards:
        assert len(word) == 1047
        assert [r.peak for r in rows[:-1]] == [90, 89, 88, 87, 86, 85, 85, 83, 82, 80]
        assert rows[-1].x[160:174] == (1004, 1006, 7, 8, 2080, 2, 3, 4, 5, 1006, 6, 7, 8, 2081)
    paths(rows, steps, 0, len(steps))
    stats["outside token examples"] += 1


def deferred_example():
    """Raw choices can double a fresh label even at a high disjoint maximum."""
    rows = [first((1, 2)*20 + (3, 4)*19)]
    steps = [(1, 2), (5, 5)]
    for i, p in enumerate(steps):
        assert rows[-1].raw[p] >= rows[-1].peak
        rows.append(rows[-1].merge(p, 5+i))
    paths(rows, steps, 0, len(steps))


def check_run(rows, pairs, mode, full=True):
    stats[mode + " runs"] += 1
    stats["steps"] += len(pairs)
    assert all(r.peak >= t.peak for r, t in zip(rows, rows[1:]))
    assert all(r.peak <= r.raw[p] for r, p in zip(rows, pairs))
    for h in range(1, len(rows)):
        for s in range(h-1, -1, -1):
            if rows[s].peak >= 2 * rows[h-1].peak:
                break
            epoch(rows, pairs, s, h, 4 if mode != "hybrid" else 7)
            if 4*rows[h-1].peak > 3*rows[s].peak:
                paths(rows, pairs, s, h)
            if full:
                check_locks(rows, s, h)


def first(word):
    return Row(word, range(len(word)+1))


def all_ties(word, mode):
    fresh = max(word)+1

    def visit(rows, pairs):
        x = rows[-1]
        candidates = legal(x, mode)
        if not candidates:
            check_run(rows, pairs, mode)
        for p in candidates:
            visit(rows+[x.merge(p, fresh+len(pairs))], pairs+[p])
    visit([first(word)], [])


def random_runs(n, seed):
    rng = Random(seed)
    for _ in range(n):
        abc = rng.randint(2, 6)
        u = tuple(rng.randrange(abc) for _ in range(rng.randint(3, 12)))
        word = ()
        for _ in range(rng.randint(2, 5)):
            word += (rng.randrange(abc),) * rng.randint(0, 4) + u
        for mode in ("raw", "disjoint", "hybrid"):
            rows, pairs = [first(word)], []
            while choices := legal(rows[-1], mode):
                p = rng.choice(choices)
                rows.append(rows[-1].merge(p, abc+len(pairs)))
                pairs.append(p)
            check_run(rows, pairs, mode)


def wave(k, level):
    """Two staggered rows and private separators enforcing one greedy order."""
    w = list(range(1, k+1)) + [k+2] + list(range(k+1)) + [k+3]
    z = k+4
    for i in range(k):
        for _ in range(level-i-1):
            w.extend((i, i+1, z))
            z += 1
    rows, pairs = [first(w)], []
    for i in range(k):
        p = (i, i+1)
        row = rows[-1]
        assert row.dis[p] == row.peak == max(row.raw.values()) == level-i
        rows.append(row.merge(p, z+i))
        pairs.append(p)
    assert rows[-1].peak == 1
    assert 2 * (level-k+1) > level
    epoch(rows, pairs, 0, k)
    check_locks(rows, 0, k, range(1, 2*k+2))
    stats["staggered rows"] += 2


def triples(k):
    """Disjoint maxima. A long dissenting interval can be rare only on B."""
    m, level = 3*k, 8*k
    core = [i for i in range(1, k+1) for _ in range(3)]
    w = [0]+core+[k+2]+core+[k+3]
    z = k+4
    for _ in range(m-1):
        w.extend([0]+core+[z])
        z += 1
    for _ in range(level-m):
        w.extend((0, 1, z))
        z += 1
    for i in range(1, k+1):
        for _ in range(level-i-m):
            w.extend((i, i, i+1, z))
            z += 1
    rows, pref, pairs = [first(w)], 0, []
    for i in range(1, k+1):
        for p in ((pref, i), (i, i)):
            assert rows[-1].dis[p] == rows[-1].peak == level-i+1
            rows.append(rows[-1].merge(p, z))
            pref = z
            z += 1
            pairs.append(p)
    b = rows[-1]
    assert b.inside(1, 1+3*k) == tuple(2+3*i for i in range(k))
    assert all(b.multiplicity[p] == m for p in b.inside(1, 1+3*k))
    assert all(p+3*k+1 not in b.index for p in b.inside(1, 1+3*k))
    assert all(b.multiplicity[p] == 1 for p in b.inside(2+3*k, 2+6*k))
    check_locks(rows, 0, 2*k, range(1, 1+3*k))
    epoch(rows, pairs, 0, 2*k)
    stats["triple examples"] += 1


def main():
    extended = "--extended" in argv
    size = 10 if extended else 8
    for k in range(1, size+1):
        for rest in product(range(2), repeat=k-1):
            for mode in ("disjoint", "raw", "hybrid"):
                all_ties((0,)+rest, mode)
    random_runs(500 if extended else 80, 314159)
    wave(12, 32)
    wave(18, 64)
    triples(6)
    triples(11)
    path_example(False)
    path_example(True)
    deferred_example()
    assert stats["left shifted paths"] and stats["right path pairs"]
    assert stats["only A"] and stats["only B"] and stats["both"]
    for key in sorted(stats):
        print(f"{key}: {stats[key]}")


if __name__ == "__main__":
    main()
