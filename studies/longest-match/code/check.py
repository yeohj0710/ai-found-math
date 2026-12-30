"""Finite checks for LongestMatch. Run with Python 3.11 or newer, assertions on."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def joins(text):
    # Hash-cons a binary split of the input. No optimality assumption is needed.
    cuts = {}

    def add(i, j):
        if j <= i + 1 or text[i:j] in cuts:
            return
        p = (i + j) // 2
        cuts[text[i:j]] = p
        add(i, p)
        add(p, j)
    add(0, len(text))
    return sorted(cuts.values())


def pieces(grammar):
    # Negative symbols denote variables, indexed by the creation round.
    out = {}
    for i, row in enumerate(grammar):
        start = 0
        for pos in range(len(row) + 1):
            if pos == len(row) or row[pos] < 0:
                if pos > start:
                    out[i, start] = row[start:pos]
                start = pos + 1
    return out


def expand(grammar):
    def get(row, used):
        result = []
        for v in row:
            if v < 0:
                assert -v not in used
                result.extend(get(grammar[-v], used | {-v}))
            else:
                result.append(v)
        return tuple(result)
    return get(grammar[0], {0})


def longest(grammar):
    # Compare arbitrary right-side positions, including variables.
    # First pass determines the length by a longest-common-prefix table.
    best = 1
    for i, u in enumerate(grammar):
        for j in range(i, len(grammar)):
            v = grammar[j]
            prev = [0] * (len(v) + 1)
            for x in reversed(range(len(u))):
                row = [0] * (len(v) + 1)
                for y in range(x + 1 if i == j else 0, len(v)):
                    if u[x] == v[y]:
                        row[y] = 1 + prev[y + 1]
                        length = min(row[y], y - x) if i == j else row[y]
                        best = max(best, length)
                prev = row
    if best == 1:
        return {}
    occ = defaultdict(list)
    for i, u in enumerate(grammar):
        for p in range(len(u) - best + 1):
            occ[u[p:p+best]].append((i, p))
    # A pair exists exactly when the two extreme occurrences are disjoint.
    return {key: sites for key, sites in occ.items()
            if sites[0][0] != sites[-1][0] or sites[-1][1]-sites[0][1] >= best}


def applies(sites, length):
    return all(i != j or x+length <= y
               for (i, x), (j, y) in zip(sites, sites[1:]))


def choices(sites, length, rng):
    if rng is None:
        for r in range(2, len(sites) + 1):
            for which in combinations(sites, r):
                if applies(which, length):
                    yield which
    else:
        nonoverlap = []
        for site in sites:
            if not nonoverlap or applies((nonoverlap[-1], site), length):
                nonoverlap.append(site)
        r = rng.choice((len(nonoverlap), 2, rng.randint(2, len(nonoverlap))))
        yield sorted(rng.sample(nonoverlap, r))


def step(grammar, word, which):
    out = [list(row) for row in grammar]
    for i, p in reversed(which):
        assert tuple(out[i][p:p+len(word)]) == word
        out[i][p:p+len(word)] = [-len(grammar)]
    return tuple(map(tuple, out)) + (word,)


def packing(text, refs, parts, M, w, counts):
    # Test the actual disjoint slabs and the rounded join map.
    taken = set()
    mass = 0
    size = M + w
    for part in parts.values():
        if len(part) < size:
            continue
        mass += len(part)
        for start in range(0, len(part)-size+1, size):
            slab = part[start:start+size]
            witness = next((cut, p) for cut in refs
                           for p in range(max(0, cut-size+1), cut)
                           if text[p:p+size] == slab)
            cut, p = witness
            key = cut, (cut-p)//w
            assert key not in taken
            taken.add(key)
    assert len(taken) <= len(refs) * ((size+w-1)//w)
    assert mass <= 2*size*len(taken)
    counts["packing tests"] += 1
    counts["slabs"] += len(taken)
    return mass


def check(text, counts, rng=None):
    refs = joins(text)
    seen = set()
    counts["inputs"] += 1

    def walk(grammar, previous):
        if grammar in seen:
            return
        seen.add(grammar)
        counts["states"] += 1
        assert expand(grammar) == text
        parts = pieces(grammar)
        S = sum(v < 0 for row in grammar for v in row)
        P = len(parts)
        terminals = sum(map(len, parts.values()))
        assert S + terminals == sum(map(len, grammar))
        options = longest(grammar)
        assert all(min(word) >= 0 for word in options)
        if not options:
            counts["terminal states"] += 1
            pairs = [u[t:t+2] for u in parts.values() for t in range(0, len(u)-1, 2)]
            assert len(set(pairs)) == len(pairs) <= len(refs)
            assert terminals <= P + 2 * len(refs)
            return
        L = len(next(iter(options)))
        assert L <= previous
        containers = {}
        for (i, p), u in parts.items():
            for k in range(len(u)):
                containers[i, p+k] = len(u)

        bins = []
        for b in (1, 2, 3):
            D = 1 << b
            a = 2 * D**((L.bit_length()-2)//b)
            w = a//2
            M = (L//w+1)*w
            assert a <= L < D*a and M-w <= L < M
            A = sum(len(u) >= a for u in parts.values())
            mass = packing(text, refs, parts, M, w, counts)
            bins.append((b, a, A, mass))
        if rng is not None:
            key = rng.choice(list(options))
            options = {key: options[key]}
        for word, sites in options.items():
            maxnum = 0
            last = None
            for p in sites:
                if last is None or applies((last, p), L):
                    maxnum += 1
                    last = p
            for which in choices(sites, L, rng):
                r = len(which)
                assert r >= 2
                counts["transitions"] += 1
                counts["strict subfamilies"] += int(r < maxnum)
                counts["multiple right sides"] += int(len({i for i, p in which}) > 1)
                nxt = step(grammar, word, which)
                new = pieces(nxt)
                assert (sum(v < 0 for row in nxt for v in row) == S+r
                        and len(new) <= P+r+1
                        and sum(map(len, new.values())) == terminals-(r-1)*L)
                for b, a, A, mass in bins:
                    e = sum(containers[p] >= L+a for p in which)
                    A1 = sum(len(u) >= a for u in new.values())
                    assert A1-A <= 1-r+2*e and e*L <= mass
                    assert (len(new)+S+r) - (P+S) <= 2*r+1
                    counts["active-count tests"] += 1
                    counts["mixed rounds"] += int(0 < e < r)
                walk(nxt, L)

    walk((text,), len(text))


def runs(text, rng, counts, b):
    # Follow all the bin totals along a full left-to-right execution.
    refs = joins(text)
    D = 1 << b
    grammar = (text,)
    record = []
    while True:
        parts = pieces(grammar)
        options = longest(grammar)
        if not options:
            break
        word = rng.choice(list(options))
        L = len(word)
        a = 2 * D**((L.bit_length()-2)//b)
        w = a//2
        M = (L//w+1)*w
        which = []
        for p in options[word]:
            if not which or applies((which[-1], p), L):
                which.append(p)
        e = 0
        for i, t in which:
            width, = [len(u) for (row, p), u in parts.items()
                      if row == i and p <= t < p+len(u)]
            e += int(width >= L+a)
        S = sum(v < 0 for row in grammar for v in row)
        mass = packing(text, refs, parts, M, w, counts)
        record.append((a, M, L, len(which), e, len(parts), S, mass))
        grammar = step(grammar, word, which)
    assert expand(grammar) == text
    P1 = len(pieces(grammar))
    S1 = sum(v < 0 for row in grammar for v in row)
    record.append((0, 0, 0, 0, 0, P1, S1, 0))
    assert all(x[:2] >= y[:2] for x, y in zip(record, record[1:]))
    J = len(refs)
    start = 0
    while start < len(record)-1:
        a, _, _, _, _, P, S, _ = record[start]
        end = start
        while record[end][0] == a:
            M = record[end][1]
            stop = end+1
            while record[stop][1] == M:
                stop += 1
            used = sum(L*e for _, _, L, r, e, *_ in record[end:stop])
            assert used <= record[end][-1]
            counts["bin totals"] += 1
            end = stop
        E = sum(x[4] for x in record[start:end])
        B = sum(x[3] for x in record[start:end])
        assert E <= 24*J*D**2
        assert B <= 2*P+4*E
        assert sum(record[end][5:7]) <= 6*(P+S)+10*E
        counts["block totals"] += 1
        start = end
    counts["full executions"] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    bound = 12 if args.extended else 10
    counts = Counter()
    for n in range(1, bound+1):
        for bits in product(range(2), repeat=n-1):
            check((0,)+bits, counts)
    print("Binary inputs through", bound, "up to complementation")
    print(dict(sorted(counts.items())))
    rng = Random(913582 if args.extended else 16421)
    samples = 400 if args.extended else 100
    more = Counter()
    examples = [(0,)*67, (0,1)*50, (0,1,1,0)*22, tuple(map(int,"012012012012010"))]
    for _ in range(samples):
        n = rng.randint(18, 90)
        sigma = rng.randint(2, 7)
        examples.append(tuple(rng.randrange(sigma) for _ in range(n)))
    for text in examples:
        check(text, more, rng)
        for b in (1, 2, 3):
            runs(text, rng, more, b)
    print("Additional examples")
    print(dict(sorted(more.items())))
    assert counts["strict subfamilies"] and more["multiple right sides"]
    assert counts["slabs"] and more["mixed rounds"] and more["bin totals"]


if __name__ == "__main__":
    main()
