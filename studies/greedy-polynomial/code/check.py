"""Finite checks of the alternating gaps construction. Standard Python only."""
from collections import Counter, defaultdict
from itertools import product
import argparse
import random


def bits(n):
    return list(product((0, 1), repeat=n))


def sep(j):
    power = j & -j
    return power.bit_length()-1, (j // power) % 256


def separator_tests(limit):
    # Materialize the binary decomposition of the separators for small records.
    groups = {}

    def make(p, u):
        key = p, u % 256
        if key not in groups:
            if p == 0:
                groups[key] = ()
            else:
                groups[key] = (make(p-1, 2*u) + ((p-1, (2*u+1) % 256),)
                               + make(p-1, 2*u+1))
        return groups[key]

    sizes = list(range(1, 514)) + [limit-3, limit-1, limit, limit+1, limit+101]
    for f in sizes:
        pos, row = 0, []
        for p in reversed(range(f.bit_length())):
            if f >> p & 1:
                if pos:
                    row.append(sep(pos))
                row.extend(make(p, pos >> p))
                pos += 1 << p
        assert pos == f and row == [sep(i) for i in range(1, f)]
    # Every repeated factor of at least u letters has a repeated prefix at
    # the previous power of two. Check the stronger spacing there.
    w = [sep(i) for i in range(1, limit+1)]
    checked = 0
    width = 1
    while width <= limit:
        last = {}
        for i in range(0, limit-width+1):
            # A witness in this interval fixes the required residue. For
            # shorter widths we check the words literally as well.
            j = ((i+width)//width)*width
            assert i < j <= i+width
            v, odd = w[j-1]
            assert (odd << v) % (256*width) == j % (256*width)
            if width <= 64:
                key = tuple(w[i:i+width])
                if key in last:
                    assert i-last[key] >= 256*width
                last[key] = i
            checked += 1
        width *= 2
    return len(sizes), checked


def best_core(rows, stats):
    """Find all maximum scores in records without crossing separators.

    The input has one weight per distinct record. Every word is injective
    in its letters. Unless a start is listed below, it always has the same
    available predecessor and so can be extended with no loss of count.
    Right extensions are grouped by their maximal common prefixes.
    """
    possible = set()
    for word in rows:
        assert len(word) == len(set(word))
        prev = None
        for x in word:
            if prev is None or x < 0 or x != prev+1:
                possible.add(x)
            prev = x
    starts = defaultdict(list)
    for w, weight in rows.items():
        for pos, x in enumerate(w):
            if x in possible and pos+1 < len(w):
                starts[x].append((w, pos, weight))
    best, winners = 0, []
    for group in starts.values():
        stack = [(group, 1)]
        while stack:
            rows_here, known = stack.pop()
            count = sum(weight for _, _, weight in rows_here)
            if count < 2:
                continue
            a, p, _ = rows_here[0]
            end = min(len(w)-i for w, i, _ in rows_here)
            for w, i, _ in rows_here[1:]:
                if end == known:
                    break
                if a[p+known:p+end] == w[i+known:i+end]:
                    continue
                lo, hi = known, end
                while hi > lo+1:
                    m = (lo+hi)//2
                    if a[p+known:p+m] == w[i+known:i+m]:
                        lo = m
                    else:
                        hi = m
                end = lo
            if end >= 2:
                stats["prefix groups"] += 1
                value = (end-1)*(count-1)
                if value >= best:
                    if value > best:
                        best = value
                        winners.clear()
                    winners.append(a[p:p+end])
            children = defaultdict(list)
            for w, i, weight in rows_here:
                if i+end < len(w):
                    children[w[i+end]].append((w, i, weight))
            for child in children.values():
                stack.append((child, end+1))
    return best, set(winners)


def literal_best(rows):
    counts = Counter()
    for w, weight in rows.items():
        for i in range(len(w)):
            for j in range(i+2, len(w)+1):
                counts[w[i:j]] += weight
    scores = {w: (len(w)-1)*(r-1) for w,r in counts.items() if r >= 2}
    high = max(scores.values(), default=0)
    return high, {w for w in scores if scores[w] == high}


def prefix_tests(seed, repetitions):
    rng = random.Random(seed)
    for _ in range(repetitions):
        rows = Counter()
        for _ in range(rng.randint(1, 9)):
            word = tuple(rng.sample(range(-4, 8), rng.randint(1, 12)))
            rows[word] += rng.randint(1, 20)
        assert best_core(rows, Counter()) == literal_best(rows)
    return repetitions


def replace(w, pat, label):
    if pat[0] in w:
        i = w.index(pat[0])
        if w[i:i+len(pat)] == pat:
            return w[:i]+(label,)+w[i+len(pat):]
    return w


def finite(d, k, e):
    """Scale down k,e when desired, and use the exact multipliers in the proof."""
    G = 8*4**d
    M, J, N = (9*k+1)*G+2*k, 8*k*(2**d-1), 2**(e+d)
    E = N+J
    floor_Z = 10**4*(M+J+1)*(E+1)
    top = 0

    def gap(length):
        nonlocal top
        top += length
        return tuple(range(top-length+1, top+1))

    C = [gap(G) for _ in range(k+1)]
    D = {(i,x): gap(8*G) for i in range(k) for x in (0,1)}
    markers = [(i, b, x) for i in range(k) for b in (0,1) for x in (0,1)]
    symbols = {(m, ()): -j for j,m in enumerate(markers, 1)}
    left_right = {(): (0,0)}
    support, program, raw = Counter(), [], {}
    Z = floor_Z*4096**(d-1)
    for h in range(d):
        a = 4**(d-h)
        for s in bits(h):
            ls, rs = left_right[s]
            for m in markers:
                i, b, x = m
                lft, rgt = (C[i], D[i,x]) if b == 0 else (D[i,x], C[i+1])
                alpha, beta = len(lft)//G, len(rgt)//G
                for v in (0,1):
                    t = s+(v,)
                    dl, dr = (5*a,a) if v == 0 else (a,5*a)
                    l, r = left_right[t] = (ls+dl, rs+dr)
                    mid = symbols[m,s]
                    p = lft[len(lft)-alpha*l:len(lft)-alpha*ls]+(mid,)+rgt[beta*rs:beta*r]
                    raw[m,t] = lft[len(lft)-alpha*l:]+(symbols[m,()],)+rgt[:beta*r]
                    lam = (len(p)-1)//a
                    assert lam in (13,41) and len(p) == 1+lam*a
                    support[m,t] = (533//lam)*(Z+(J-len(program))*(E+1))
                    y = symbols[m,t] = -(len(symbols)+1)
                    program.append((m,t,y,p,a,Z))
        Z //= 4096
    assert len(program) == J
    active = Counter()
    for (m,t), f in support.items():
        weight = f-support[m,t+(0,)]-support[m,t+(1,)]
        assert weight > 0
        active[raw[m,t]] += weight
    main = {}
    for xs in bits(e):
        middle = ()
        for i in range(k):
            x = xs[i % e]
            if i:
                middle += C[i]
            middle += (symbols[(i,0,x),()],)+D[i,x]+(symbols[(i,1,x),()],)
        for t in bits(d):
            l,r = left_right[t]
            main[xs,t] = C[0][-l:]+middle+C[-1][:r]
    assert len(main) == N
    defs = []
    stats = Counter()
    stats["input letters"] = (sum(len(w) for w in main.values())+N+J-1
                              +sum((len(w)+1)*f-1 for w,f in active.items()))
    for m,t,y,pat,a,Z in program:
        core = active+Counter(main.values())+Counter(defs)
        score, winners = best_core(core, stats)
        assert winners == {pat}, (m,t,score,len(winners))
        # Upper bound on any word using a still active separator.
        assert score >= 533*a*Z
        for w, f in active.items():
            assert 2*(len(w)+1)*f < 128*score
        tmp = Counter()
        used = 0
        for w, f in active.items():
            new = replace(w,pat,y)
            if new != w:
                used += f
            if len(new)>1:
                tmp[new] += f
        assert used == support[m,t]
        active = tmp
        for key,w in main.items():
            main[key] = replace(w,pat,y)
        defs = [replace(w,pat,y) for w in defs]+[pat]
        stats["maxima"] += 1
    assert not active
    final_A = {symbols[(i,0,x),t] for i in range(k) for x in (0,1) for t in bits(d)}
    observed = set()
    for (xs,t),w in main.items():
        row = tuple(a for a in w if a in final_A)
        assert row == tuple(symbols[(i,0,xs[i%e]),t] for i in range(k))
        for start in range(k-e+1):
            observed.add(row[start:start+e])
    assert len(observed) == (k-e+1)*N
    stats["projected factors"] = len(observed)
    print("rows", (d,k,e), dict(stats), flush=True)


def full_parameters(d):
    """Check all margins and decode every row seed at the paper's k and e."""
    k, e, G = 2**d, 2*d, 8*4**d
    intervals = []
    output = set()
    for t in bits(d):
        left = sum(4**(d-h)*(5-4*b) for h,b in enumerate(t))
        right = sum(4**(d-h)*(1+4*b) for h,b in enumerate(t))
        intervals.append((right,G-left))
        recovered = []
        for h in range(d):
            a = 4**(d-h)
            margin = left
            for pos in range(2*k):
                alpha, beta = (1,8) if pos%2 == 0 else (8,1)
                available = beta*8*a if pos+1<2*k else right
                choices = [(v,l,r) for v,l,r in ((0,5*alpha*a,beta*a),(1,alpha*a,5*beta*a))
                           if l<=margin and r<=available]
                v,l,r = choices[0]
                if pos == 0:
                    recovered.append(v)
                    left -= l
                assert v == recovered[-1]
                margin = available-r
            right = margin
        assert left == right == 0 and tuple(recovered)==t
        output.add(tuple(recovered))
    assert len(output)==k
    intervals.sort()
    assert all(b-a==8 for a,b in intervals)
    assert all(b<=c for (_,b),(c,_) in zip(intervals,intervals[1:]))
    count = 0
    # A recovered t is independent of which row seed was used. With the
    # starting position and t fixed, compare the literal cyclic bit windows.
    for start in range(k-e+1):
        seen = set()
        for seed in bits(e):
            seen.add(tuple(seed[(start+j)%e] for j in range(e)))
        assert len(seen) == 2**e
        count += len(seen)*len(output)
    assert count == (k-e+1)*2**(d+e)
    print("full", (d,k,e), "margins", k, "projected factors", count, flush=True)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions for these checks.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    print("separators", separator_tests(16384 if args.extended else 4096), flush=True)
    print("prefix tests", prefix_tests(993112 if args.extended else 57361,
                                       1500 if args.extended else 300), flush=True)
    if args.extended:
        finite(1, 6, 3)
        finite(2, 5, 4)
        full_parameters(6)
    else:
        finite(1, 2, 2)
        finite(2, 4, 4)
        full_parameters(5)
    print("All checks passed.", flush=True)


if __name__ == "__main__":
    main()
