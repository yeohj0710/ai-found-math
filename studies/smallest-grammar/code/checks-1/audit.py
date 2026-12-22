"""Second finite audit for the structural lemmas, using deliberately different methods.

Use 'python -B audit.py'. No files, network, nondeterministic seeds, or solvers.
The primary grammar construction and tests live in sgp.py and verify.py.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import ceil
from random import Random
import json

import sgp

counts = Counter()


def binary_dag(rng, rounds, cap):
    """Repeated references, both-skewed paths, and empty skip edges occur naturally."""
    words = [bytes([c]) for c in range(3)]
    edges = [None] * 3
    for _ in range(rounds):
        x = rng.randrange(len(words))
        y = rng.randrange(len(words))
        if rng.randrange(4) == 0:
            x = len(words)-1
            y = rng.randrange(3)
        if rng.randrange(4) == 0:
            y = x
        if rng.randrange(2):
            x,y = y,x
        if len(words[x])+len(words[y]) <= cap:
            words.append(words[x]+words[y])
            edges.append((x,y))
    # Every vertex is reachable from some tested root. The statement holds
    # simultaneously for all vertices, so no special choice of root is needed.
    return words, edges


def packing(words, edges, H, s, suffix=False):
    parent, skip, depth, roots = {}, {}, {}, set()
    for x, t in enumerate(words):
        if len(t) <= H:
            continue
        a,b = edges[x][::-1] if suffix else edges[x]
        if len(words[a]) > H:
            parent[x] = a
            skip[x] = 0
        elif len(words[b]) > H:
            parent[x] = b
            skip[x] = len(words[a])
        else:
            roots.add(x)
            depth[x] = 0
            continue
        depth[x] = depth[parent[x]] + skip[x]
    marked = roots.copy()
    paid = set()
    for x in sorted(depth, key=depth.get, reverse=True):
        u = x
        path = []
        while u not in marked:
            path.append(u)
            if depth[x] - depth[parent[u]] >= s:
                assert sum(min(s,skip[v]) for v in path) >= s
                assert paid.isdisjoint(path)
                marked.add(u)
                paid.update(path)
                counts["disjoint_charges"] += 1
                break
            u = parent[u]
    assert (len(marked) - len(roots))*s <= sum(min(s,v) for v in skip.values())
    # Independently inspect every visible prefix, not only those on paid paths.
    result = [words[x][-H:] if suffix else words[x][:H] for x in marked]
    cut = ceil(s) - 1
    for x in depth:
        fragment = words[x][-H:] if suffix else words[x][:H]
        tested = fragment[:H-cut] if suffix else fragment[cut:]
        assert any(tested in w for w in result)
        counts["prefix_or_suffix"] += 1
    return result


def check_packing(rng):
    for _ in range(72):
        words, edges = binary_dag(rng,80,75)
        for B in (Fraction(9,4),Fraction(27,8),Fraction(81,16)):
            s = Fraction(1)
            count = 0
            while s <= max(map(len,words)):
                H = int(s*B*B)
                visible = [t for t in words if s <= len(t) <= H]
                visible += packing(words,edges,H,s)
                visible += packing(words,edges,H,s,True)
                count += len(visible)
                factors = {b""}
                for w in visible:
                    for i in range(len(w)):
                        factors.update(w[i:j] for j in range(i+1,len(w)+1))
                trim = ceil(s)-1
                fragments = set()
                for word in words:
                    for i in range(len(word)):
                        fragments.update(word[i:j] for j in range(i+1,min(i+H,len(word))+1))
                def piece(f):
                    return len(f) <= trim or f[trim:] in factors or f[:len(f)-trim] in factors
                for f in fragments:
                    assert piece(f) or any(piece(f[:i]) and piece(f[i:]) for i in range(1,len(f)))
                counts["dag_fragments"] += len(fragments)
                s *= B
            assert count <= 15 * len(words)


def flat_list(t, h):
    """Fixed length windows, entirely independent of grammars and their parses."""
    n = len(t)
    if 2*h >= n:
        return [(0,n)]
    first = {}
    for i in range(n-h+1):
        first.setdefault(t[i:i+h],i)
    delta = [0]*(n+1)
    for a in first.values():
        delta[a] += 1
        delta[a+h] -= 1
    active, size = 0, 0
    centered = set()
    for i in range(n):
        active += delta[i]
        if active:
            size += 1
            if h <= i <= n-h:
                s = t[i-h:i+h]
                assert t.find(s) == i-h and s not in centered
                centered.add(s)
    assert size <= 2*h+len(centered)
    grid = {a//h for a in first.values()}
    assert h*len(grid) <= 2*size
    spans = [(j*h,min(n,(j+2)*h)) for j in sorted(grid)]
    for w in first:
        assert any(w in t[a:b] for a,b in spans)
    counts["flat_cover_distinct_factors"] += len(first)
    return spans


def attractor(t):
    positions = defaultdict(int)
    for i in range(len(t)):
        for j in range(i+1,len(t)+1):
            positions[t[i:j]] |= (1<<j) - (1<<i)
    events = set(positions.values())
    for k in range(1,len(t)+1):
        for sites in combinations(range(len(t)),k):
            mask = sum(1<<i for i in sites)
            if all(mask & choices for choices in events):
                return k
    raise AssertionError("no attractor")


def check_attractors():
    for sigma, last in ((2,9),(3,6)):
        for n in range(1,last+1):
            for a in product(range(sigma), repeat=n):
                t = bytes(a)
                gamma = attractor(t)
                delta = sgp.substring_complexity(t)
                z = len(sgp.previous_phrases(t))
                assert delta <= gamma <= z
                for h in range(1,n+1):
                    spans = flat_list(t,h)
                    assert len(spans) <= 4 + 4*delta
                # Check the proof by disjoint source starts at each phrase length scale.
                left = 0
                windows = defaultdict(set)
                for end in sgp.previous_phrases(t):
                    m = 1 << ((end-left).bit_length()-1)
                    if end < n and left >= m and left+3*m <= n:
                        for i in range(left-m,left):
                            w = t[i:i+4*m]
                            assert t.find(w) == i and w not in windows[m]
                            windows[m].add(w)
                            counts["novel_windows"] += 1
                        assert len(windows[m]) <= 4*m*delta
                    left = end
                counts["exact_attractors"] += 1


def high_powers(t, b):
    """Transfer across a dyadic scale with both old and interim cuts recorded."""
    y = sgp.compress(t,b=b,keep=True)
    runs = {}
    for step in y.steps:
        for (a,end), m in step.merged.items():
            if m.kind != "run":
                continue
            key = m.step,m.base
            if key not in runs or m.arity > runs[key][0]:
                runs[key] = m.arity,a,end,m.period
    charges = Counter()
    h = 1
    while 16*h <= len(t):
        pairs = {key:val for key,val in runs.items()
                 if 8*3**key[0] <= h*2**key[0] and 16*h <= val[2]-val[1]}
        if pairs:
            # The identity of the original power is deliberately forgotten.
            # Find a long homogeneous block stretch in a fixed list occurrence.
            # Python byte slices are exact and hash collisions preserve equality.
            reps = {}
            for key, (k,a,end,p) in pairs.items():
                word = t[a:a+16*h]
                i = t.rfind(word)
                assert i >= 0
                if i != a:
                    counts["changed_occurrence"] += 1
                target = (i, i+16*h)
                step = y.steps[key[0]]
                old = [x for x in step.before if i+h <= x.start and x.end <= i+15*h]
                assert old and all(x.label == key[1] for x in old)
                l, r = old[0].start, old[-1].end
                assert r-l >= 5*h
                assert not any(l < x.start < r for x in step.interim)
                for other, (oa,ob) in reps.items():
                    if min(ob,r)-max(oa,l) >= h:
                        assert other == key
                reps[key] = (l,r)
                # Test the option of an unaligned substring within the power too.
                assert t[a:a+p] * k == t[a:end] and target[1] <= len(t)
                charges[key] += 1
                counts["dyadic_transfers"] += 1
        h *= 2
    for key,(k,*_) in runs.items():
        if k >= 2**14:
            assert k <= 1 << (14*charges[key])
            counts["very_large_exponents"] += 1


def check_misses():
    # On a binary input of arbitrary length, a missing substring must be
    # installed by its first failed row. Check the combinatorial step alone.
    rng = Random(20261222)
    for _ in range(50):
        prototype = [bytes(rng.randrange(12) for _ in range(rng.randrange(15,35)))
                     for _ in range(4)]
        pool = {w[i:j] for w in prototype for i in range(len(w)) for j in range(i+2,len(w)+1)}
        rows = {}
        for i in range(120):
            row = b""
            for _ in range(2):
                w = rng.choice(prototype)
                l,r = sorted(rng.sample(range(len(w)+1),2))
                row += w[l:r] + bytes([rng.randrange(15)])
            rows[i] = tuple(row)
        builder = sgp.Builder()
        names = {x:-1-x for x in range(15)}
        _, misses = sgp._short(builder, rows,names,4)
        unseen = set(pool)
        for q in misses:
            row = bytes(q)
            exposed = {row[i:j] for i in range(len(row)) for j in range(i+2,len(row)+1)}
            assert unseen & exposed
            unseen -= exposed
        counts["hidden_rows"] += len(rows)
        counts["witnessed_installations"] += len(misses)


if __name__ == "__main__":
    r = Random(5783)
    check_attractors()
    check_packing(r)
    check_misses()
    high_powers(b"A"*18001 + b"BB" + b"A"*17003 + b"B"*17413, 3)
    high_powers(b"abc"*2407 + b"bbb" + b"bca"*2431 + b"dd"*2741, 4)
    for key in ("changed_occurrence","very_large_exponents","disjoint_charges",
                "novel_windows","witnessed_installations"):
        assert counts[key] > 0
    print(json.dumps(dict(sorted(counts.items())),indent=2))
