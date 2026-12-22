"""Independent finite checks for sgp.py. Pure Python 3.10+, no network or data files.

These are regression and falsification tests. No finite enumeration proves a
universal approximation bound or verifies the priority of a result.
"""
from __future__ import annotations

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, permutations
from math import factorial
from random import Random
import argparse
import json

import sgp

stats = Counter()


def expand(rules, expected):
    """Read the public grammar format only. Check references, size and reachability."""
    n = len(expected)
    text = []
    cost = 0
    used = set()
    for i, row in enumerate(rules):
        assert row
        cost += len(row)
        a = []
        for t in row:
            assert type(t) is int and t < i
            if t >= 0:
                a.extend(text[t])
                used.add(t)
            else:
                a.append(-1 - t)
            assert len(a) <= n
        text.append(tuple(a))
    assert text[-1] == expected and used == set(range(len(text) - 1))
    return cost


def min_parse(t, dictionary):
    # An independent right-to-left shortest parse, defaulting to one literal.
    n = len(t)
    dist = [0] * (n + 1)
    for i in reversed(range(n)):
        dist[i] = dist[i+1] + 1
        for w in dictionary:
            if w != t and t[i:i+len(w)] == w:
                dist[i] = min(dist[i], 1 + dist[i+len(w)])
    return dist[0]


def exact(t, via_partitions=False):
    """Use either repeated factors or independent partition representatives."""
    n = len(t)
    if via_partitions:
        sets = set()
        for mask in range(1 << (n - 1)):
            cuts = [0] + [i for i in range(1, n) if mask >> (i-1) & 1] + [n]
            sets.add(frozenset(t[a:b] for a, b in zip(cuts, cuts[1:]) if 1 < b-a < n))
    else:
        # A reachable variable with just one use can be inlined. Two uses
        # of the same variable cannot nest in an acyclic derivation.
        choices = set()
        for length in range(2, n//2 + 1):
            for i in range(n - 2*length + 1):
                w = t[i:i+length]
                if any(t[j:j+length] == w for j in range(i+length, n-length+1)):
                    choices.add(w)
        choices = sorted(choices)
        sets = (frozenset(x for i, x in enumerate(choices) if mask >> i & 1)
                for mask in range(1 << len(choices)))
    opt = n
    for d in sets:
        if 2 * len(d) >= opt:
            continue
        cost = min_parse(t, d) + sum(min_parse(w, d) for w in d)
        opt = min(opt, cost)
    return opt


def naive_lz(t):
    i = 0
    while i < len(t):
        h = 1
        for j in range(i):
            u = 0
            while i + u < len(t) and t[j+u] == t[i+u]:
                u += 1
            h = max(u, h)
        i += h
        yield i


def histories(a, b, t):
    """Reconstruct both directions of child-list naming, independently of ids."""
    forward, reverse = {}, {}
    j = 0
    for x in b:
        assert x.start == a[j].start
        k = j
        while j < len(a) and a[j].end <= x.end:
            j += 1
        assert j > k and a[j-1].end == x.end
        key = tuple(y.label for y in a[k:j])
        assert forward.setdefault(key, x.label) == x.label
        assert reverse.setdefault(x.label, key) == key
    assert j == len(a) and b[0].start == 0 and b[-1].end == len(t)


def densities(blocks, s):
    # Maximize the violation over all pairs of first and last intersected blocks.
    p, q = s.numerator, s.denominator
    best = None
    for j, x in enumerate(blocks):
        if best is not None:
            assert (j + 1 - 9)*p - 9*q*(x.start + 2) + best <= 0
        val = 9*q*x.end - j*p
        best = val if best is None else max(best, val)
    stats["interval_density_pairs"] += len(blocks)*(len(blocks)-1)//2


class ContextNames:
    """Collision-free names of equal-length fragments by doubling."""
    def __init__(self, t):
        self.levels = [t]
        self.n = len(t)

    def ids(self, span):
        k = 1
        while 2*k <= span:
            h = k.bit_length()
            if h == len(self.levels):
                prev = self.levels[-1]
                ids = {}
                self.levels.append([ids.setdefault(ab, len(ids)) for ab in zip(prev, prev[k:])])
            k *= 2
        col = self.levels[k.bit_length()-1]
        for i in range(self.n - span + 1):
            yield col[i], col[i + span - k]


def locality(table, blocks, r):
    if not r or 2*r > table.n:
        return
    cuts = {x.start for x in blocks}
    seen = {}
    for i, name in enumerate(table.ids(2*r), r):
        value = i in cuts
        assert seen.setdefault(name, value) == value
    stats["context_positions"] += table.n - 2*r + 1


def windows(t, blocks, radius, ends):
    labels = [x.label for x in blocks]
    for k in range(1, min(len(blocks), 11 if len(t) < 80 else 4) + 1):
        seen = set()
        marked = set()
        for j in range(len(blocks)-k + 1):
            word = tuple(labels[j:j+k])
            seen.add(word)
            a, b = blocks[j].start - radius, blocks[j+k-1].end + radius
            # An exclusive phrase end E represents the character at E-1.
            if a < 0 or b > len(t) or bisect_right(ends, a) < bisect_right(ends, b):
                marked.add(word)
        assert seen == marked
        stats["distinct_windows"] += len(seen)


def audit_order(step):
    u = 3**step.j // 2**step.j
    k0, w = step.cutoff, step.limit
    ranks = step.order
    tuples = {}
    chunk = []
    for b in [*step.interim, None]:
        if b is not None and b.size <= u:
            assert not chunk or chunk[-1] != b.label
            chunk.append(b.label)
        else:
            for i in range(len(chunk)):
                for j in range(i+k0, min(len(chunk), i+w) + 1):
                    t = tuple(chunk[i:j])
                    tuples[t] = 1 + (tuples.get(t, 0) if len(t) == w else 0)
            chunk = []
    measured = 0
    by_len = Counter()
    for t, freq in tuples.items():
        k, h = len(t), (len(t)+1)//2
        for seq in (t[:h], tuple(reversed(t[k-h:]))):
            if len(set(seq)) == h:
                by_len[h] += k**3 * freq
            if all(ranks[a] < ranks[b] for a, b in zip(seq, seq[1:])):
                measured += k**3 * freq
        if k == w:
            stats["cutoff_windows_with_multiplicity"] += freq
    expected = sum(Fraction(count, factorial(h)) for h, count in by_len.items())
    assert measured == step.realized and step.expected == expected and measured <= expected
    distinct = {}
    for block in step.after:
        m = step.merged.get((block.start, block.end))
        if m and m.kind == "group" and m.arity >= k0:
            distinct[block.label] = m.arity
    assert sum(k * min(w,k)**2 for k in distinct.values()) <= measured
    stats["order_tests"] += len(tuples)


def audit_periods(step, t, r):
    pmap = {}
    for (a, b), m in step.merged.items():
        if m.kind != "run":
            continue
        p = m.period
        assert t[a:b] == t[a:a+p] * m.arity
        if m.arity >= 512:
            assert 3**step.j <= 18*p*2**step.j
            assert b-a >= 2*r + 4*p
            stats["high_exponent_runs"] += 1
        if b-a >= 2*r + 4*p:
            root = t[a:a+p]
            rotations = {root[i:] + root[:i] for i in range(p)}
            assert len(rotations) == p
            key = min(rotations)
            assert pmap.setdefault(key, m.base) == m.base
            stats["period_transfers"] += 1


def audit_lifetimes(t, y):
    assignments = set()
    b = y.b
    for tr in y.transitions:
        rep = {}
        for x in y.steps[tr.hi-1].after:
            rep.setdefault(x.label, x)
        for label, (m, length) in tr.long.items():
            stats["long_" + m.kind] += 1
            x = rep[label]
            assert length == x.size
            assert length * 2**(tr.hi+b) > 3**(tr.hi+b)
            assert m.arity >= (3**b + 2**b - 1)//2**b
            if m.kind != "run":
                continue
            keys = []
            for h in range(tr.hi, len(y.steps)+1, b):
                if length * 2**h <= 3**h:
                    break
                blocks = y.steps[h-1].after
                i = bisect_left(blocks, x.start, key=lambda v:v.start)
                assert blocks[i][:2] == x[:2]
                key = h, blocks[i].label
                assert key not in assignments
                assignments.add(key)
                keys.append(key)
            assert keys
            assert length * 2**len(y.steps) <= 3**len(y.steps)
    stats["lifetime_slots"] += len(assignments)


def inspect(t, *, detailed=True, **kw):
    t = tuple(t)
    y = sgp.compress(t, keep=True, literal=False, **kw)
    assert expand(y.rules, t) == y.cost <= y.unpruned_cost
    ends = sgp.previous_phrases(t)
    assert y.z == len(ends) and y.delta <= y.z <= y.cost
    if len(t) <= 180:
        assert ends == list(naive_lz(t))
        assert y.delta == max(Fraction(len({t[i:i+k] for i in range(len(t)-k+1)}),k)
                              for k in range(1,len(t)+1))
        stats["delta_bruteforce"] += 1
    else:
        assert len(y.top) <= 18
    if detailed:
        names = ContextNames(t)
        r = 0
        for step in y.steps:
            s = Fraction(3, 2)**step.j
            u = int(s)
            histories(step.before, step.interim, t)
            histories(step.interim, step.after, t)
            for p, rr, sc in ((step.interim, r+u, s), (step.after, r+3*u, s*Fraction(3, 2))):
                densities(p, sc)
                locality(names, p, rr)
                windows(t, p, rr, ends)
            audit_order(step)
            audit_periods(step, t, r)
            r += 3*u
        audit_lifetimes(t, y)
    for tr in y.transitions:
        stats["installed_rows"] += len(tr.missed)
        stats["short_rows"] += len(tr.rows)
        for tag, cost in tr.cost.items():
            stats["cost_" + tag] += cost
    stats["grammars"] += 1
    return y


class GrammarGraph:
    """A binary graph extracted AFTER compression only to test the list lemma."""
    def __init__(self, rules, t, reverse=False):
        self.t = t
        self.children, self.size = {}, {}
        nodes = []
        for row in rules:
            refs = []
            for x in row:
                if x < 0:
                    self.size[x] = 1
                    refs.append(x)
                else:
                    refs.append(nodes[x])
            if reverse:
                refs.reverse()
            x = refs[0]
            for a in refs[1:]:
                v = len(self.children)
                self.children[v] = (a, x) if reverse else (x, a)
                self.size[v] = self.size[x] + self.size[a]
                x = v
            nodes.append(x)
        root = nodes[-1]
        assert self.size[root] == len(t)
        self.start = {root:0}
        for v in reversed(self.children):
            a, b = self.children[v]
            self.start.setdefault(a, self.start[v])
            self.start.setdefault(b, self.start[v] + self.size[a])
        assert set(self.start) == set(self.size)

    def list_at(self, s, H):
        """Minimize crossing count over all distinct shifts. All arithmetic exact."""
        H = int(H)
        result = [(self.start[v], self.start[v]+m) for v, m in self.size.items() if s <= m <= H]
        for rev in (False, True):
            down, edges, marked = {}, {}, set()
            for v, (l, r) in self.children.items():
                if self.size[v] <= H:
                    continue
                x, y = (r, l) if rev else (l, r)
                if self.size[x] > H:
                    edges[v] = x, 0
                elif self.size[y] > H:
                    edges[v] = y, self.size[x]
                else:
                    marked.add(v)
                    down[v] = 0
                    continue
                child, skip = edges[v]
                down[v] = down[child] + skip
            p, q = s.numerator, s.denominator
            shifts = sorted({0, *[(-d*q) % p for d in down.values()]})
            def hits(theta):
                return {v for v, (u, _) in edges.items() if
                        (down[v]*q + theta)//p != (down[u]*q + theta)//p}
            best = min((hits(theta) for theta in shifts), key=len)
            assert len(best)*p <= sum(min(p, w*q) for _, w in edges.values())
            marked.update(best)
            for v in down:
                u = v
                while u not in marked:
                    u = edges[u][0]
                assert down[v] - down[u] < s
            for v in marked:
                i = self.start[v] + (self.size[v] - H if rev else 0)
                result.append((i, i+H))
        return result

    def check_all_fragments(self, s, H, spans):
        # No descent through the rule graph here. Explicit membership only.
        n = len(self.t)
        trim = (s.numerator-1)//s.denominator
        found = {()}
        for a, b in spans:
            for i in range(a, b):
                found.update(self.t[i:j] for j in range(i+1, b+1))
        piece = {(i, i) for i in range(n+1)}
        for length in range(1, min(n, int(H))+1):
            for i in range(n-length+1):
                j = i + length
                if (length <= trim or self.t[i+trim:j] in found or self.t[i:j-trim] in found):
                    piece.add((i,j))
                assert (i, j) in piece or any((i,k) in piece and (k,j) in piece for k in range(i+1,j))
                stats["list_fragments"] += 1

    def check_rows(self, spans, fine, tr):
        # Mark how far a direct reference into any auxiliary occurrence reaches.
        indexes = defaultdict(list)
        for a, b in spans:
            row = tuple(x.label for x in fine if a <= x.start and x.end <= b)
            for i, x in enumerate(row):
                indexes[x].append((row, i))
        for row in tr.rows.values():
            n = len(row)
            singletons = list(range(n+1))
            for _ in range(2):
                original = list(singletons)
                for i, x in enumerate(row):
                    h = 0
                    for piece, offset in indexes[x]:
                        j = 0
                        while i+j < n and offset+j < len(piece) and piece[offset+j] == row[i+j]:
                            j += 1
                        h = max(h, j)
                    singletons[i+h] = min(singletons[i+h], original[i])
                    singletons[i+1] = min(singletons[i+1], singletons[i]+1)
                # Allow the hidden reference to stop early.
                for i in range(n-1, -1, -1):
                    singletons[i] = min(singletons[i], singletons[i+1])
            assert singletons[-1] <= 274
            stats["checked_hidden_rows"] += 1

    def check(self, y, *, thorough=True):
        for base, a in ((Fraction(3,2)**y.b, 2), (Fraction(2), 4)):
            s, count, j = Fraction(1), 0, 0
            while s <= len(self.t):
                H = s * base**a
                spans = self.list_at(s, H)
                assert all(0 <= l < r <= len(self.t) and r-l <= H for l, r in spans)
                if thorough:
                    self.check_all_fragments(s, H, spans)
                if a == 2 and j < len(y.transitions):
                    tr = y.transitions[j]
                    self.check_rows(spans, y.steps[tr.lo].before, tr)
                count += len(spans)
                stats["forest_scales"] += 1
                s *= base
                j += 1
            assert count <= (3*a + 9) * len(self.size)
            stats["list_words"] += count


def powers_in_text(t, graph):
    """Check the disjoint-class argument at each dyadic scale by explicit rotation."""
    n = len(t)
    source = defaultdict(int)
    for p in range(1, n//16 + 1):
        for i in range(n - 16*p + 1):
            w = t[i:i+p]
            if t[i:i+16*p] != w*16:
                continue
            rotations = {w[h:]+w[:h] for h in range(p)}
            if len(rotations) < p:
                continue
            k = 16
            while t[i+k*p:i+(k+1)*p] == w:
                k += 1
            source[min(rotations)] = max(source[min(rotations)], k)
    s = 1
    while 16*s <= n:
        spans = graph.list_at(Fraction(s), 16*s)
        loads = Counter()
        for w, k in source.items():
            p = len(w)
            if not (p <= s and 16*s <= k*p):
                continue
            possible = {(w[h:] + w[:h]) * ((7*s+p-1)//p) for h in range(p)}
            possible = {x[:7*s] for x in possible}
            for a,b in spans:
                if any(t[i:i+7*s] in possible for i in range(a, b-7*s+1)):
                    loads[a,b] += 1
                    break
            else:
                raise AssertionError("unrepresented periodic class")
            stats["root_scale_charges"] += 1
        # Three length-7s fragments with pairwise overlap under 2s cannot fit.
        assert max(loads.values(), default=0) <= 2
        s *= 2


def order_oracle():
    for k0, w in ((3,5),(4,6)):
        for r in range(2,7):
            a = tuple(range(r))
            chunks = [a + a[::-1][1:] + a[1:] + a[-2::-1], a + a]
            rank, mean, realized = sgp._order(chunks,k0,w)
            events = sgp._tests(chunks,k0,w)
            def measure(seq):
                ids = {x:i for i,x in enumerate(seq)}
                return sum(v for key, v in events.items()
                           if list(map(ids.get, key)) == sorted(ids[x] for x in key))
            chosen = tuple(sorted(rank, key=rank.get))
            assert measure(chosen) == realized
            all_orders = [(p, measure(p)) for p in permutations(a)]
            last = mean
            for k in range(r+1):
                scores = [z for p, z in all_orders if p[:k] == chosen[:k]]
                current = Fraction(sum(scores), len(scores))
                assert current <= last and (k or current == mean)
                last = current
            stats["permutations"] += len(all_orders)


def snapshots(k):
    a = list(range(k))
    out = a.copy()
    for i in range(k):
        index = int(format(i, "0%db" % (k.bit_length()-1))[::-1], 2)
        a[index] = k+i
        out += [2*k+i] + a
    return tuple(out)


def adversarial(rng):
    x, y = (0,), (0,1)
    for _ in range(14):
        x, y = y, y+x
    t = tuple(i.bit_count() & 1 for i in range(4096))
    yield "fibonacci", y
    yield "thue_morse", t
    yield "unary", (1,)*8192
    yield "alphabet", tuple(range(257))
    yield "snapshots", snapshots(64)
    yield "varied_powers", sum(((3,8,6)*k + (888+i,) for i,k in
                                   enumerate((2,3,14,200,672,551,166,397,53,700))), ())
    yield "rotated_powers", tuple((i%5)+2 for i in range(3410)) + (0,) + tuple((i+1)%5+2 for i in range(3370))
    yield "gaps", sum(((0,)*k+(1,) for k in [2**i-1 for i in range(1,12)] + [790,891,790,791]), ())
    yield "large_alphabet", tuple(rng.randrange(60)*100000000000000 for _ in range(1597))
    yield "copies", sum((t[j:j+190] for j in range(41, -1, -1)), ())


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--deep", action="store_true", help="extend the finite enumerations")
    args = p.parse_args()
    rng = Random(775997)
    worst = Fraction(1)
    order_oracle()
    for arity, limit in ((2, 11 if args.deep else 9), (3, 7 if args.deep else 5)):
        for n in range(1, limit+1):
            for t in product(range(arity), repeat=n):
                y = inspect(t)
                g = exact(t)
                if n <= 7 or (args.deep and n <= 8):
                    assert g == exact(t, via_partitions=True)
                    stats["optimum_double_checks"] += 1
                assert y.z <= g <= min(y.cost,n)
                worst = max(worst, Fraction(min(y.cost,n),g))
                stats["exact_optima"] += 1
                if n <= 6 or (args.deep and n <= 8):
                    h = inspect(t, b=3, budget=2)
                    for backwards in (True, False):
                        GrammarGraph(h.rules,t,backwards).check(h)
    for _ in range(240 if args.deep else 50):
        n, a = rng.randrange(7,51), rng.randrange(2,12)
        t = tuple(rng.randrange(a) for _ in range(n))
        y = inspect(t, b=rng.randrange(2,6), budget=rng.randrange(1,6))
        GrammarGraph(y.rules,t,rng.choice((True, False))).check(y)
    examples = []
    for name, t in adversarial(rng):
        y = inspect(t)
        examples.append([name,len(t),y.z,min(y.cost,len(t))])
        # Stress the table and interval arguments at small and large scales.
        if name in ("varied_powers", "unary", "rotated_powers", "gaps", "fibonacci"):
            graph = GrammarGraph(y.rules,t)
            graph.check(y, thorough=False)
            short = t[:304]
            other = inspect(short, b=4, budget=4)
            powers_in_text(short,GrammarGraph(other.rules,short))
        if args.deep:
            inspect(t, b=4, budget=6)
    # A deliberately large stride on a small word reaches the default budget.
    t = tuple(range(310)) + (0,1)
    y = inspect(t, b=15)
    assert any(tr.missed for tr in y.transitions)
    GrammarGraph(y.rules, t).check(y, thorough=False)
    for key in ("cost_groups","cost_tables","cost_digits","cost_bases","cost_installed",
                "root_scale_charges","lifetime_slots","period_transfers"):
        assert stats[key] > 0, key
    print(json.dumps({"counts":dict(sorted(stats.items())), "adversarial_n_z_cost":examples,
                      "max_ratio_on_enumerated_inputs_only":str(worst)}, indent=2))


if __name__ == "__main__":
    main()

