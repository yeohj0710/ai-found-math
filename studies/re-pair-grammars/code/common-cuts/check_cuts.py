"""Finite checks for the common-cut proof. Use the standard Python interpreter."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import groupby
from random import Random

if not __debug__:
    raise SystemExit("Run Python without -O so assertions are enabled.")

stats = Counter()


class Grammar:
    """Variables are their literal expansions. A distinct integer wraps each output."""

    def __init__(self, words, split):
        self.words = words
        self.rules = {}
        self.copies = defaultdict(list)
        self.starts = {}
        for i, word in enumerate(words):
            start = self.starts.setdefault(word, len(self.starts))
            self.rules[start] = [(word, 0)]
            self.copies[start].append((i, 0))
            self.visit(word, i, 0, split)

    def visit(self, text, i, offset, split):
        self.copies[text].append((i, offset))
        if text not in self.rules:
            k = split(len(text))
            self.rules[text] = ([(text[:k], 0), (text[k:], k)]
                                if len(text) > 1 else [])
        for child, shift in self.rules[text]:
            self.visit(child, i, offset + shift, split)

    def join(self, w, start, end):
        node = self.words[w]
        while True:
            (_, _), (right, k) = self.rules[node]
            if end <= k:
                node = node[:k]
            elif start >= k:
                node, start, end = right, start - k, end - k
            else:
                return node, k - start

    def intersection(self, stage):
        result = {}
        for node in self.rules:
            length = len(node if isinstance(node, str) else self.words[self.copies[node][0][0]])
            copies = self.copies[node]
            sets = [{k - at for k in stage.index[w] if at <= k <= at + length}
                    for w, at in copies]
            shared = set.intersection(*sets)
            if shared:
                lo, hi = min(shared), max(shared)
                for raw in sets:
                    assert {b for b in raw if lo <= b <= hi} == shared
            result[node] = shared
        return result

    def stop(self, w, b, left, right, common):
        node = self.starts[self.words[w]]
        while True:
            assert {b, left, right} <= common[node]
            inside = [(u, start) for u, start in self.rules[node]
                      if start <= left and right <= start + len(u)]
            if not inside:
                assert len(self.rules[node]) == 2
                return "join", node, None, b
            (u, start), = inside
            if not {b-start, left-start, right-start} <= common[u]:
                case = "side" if b-start in common[u] else "list"
                return case, node, (u, start), b
            node = u
            b, left, right = b-start, left-start, right-start


def offsets(tokens):
    a = [0]
    for value in tokens:
        a.append(a[-1] + len(value))
    return a


class Stage:
    def __init__(self, rows, weights):
        self.rows = rows
        self.pos = [offsets(row) for row in rows]
        self.index = [{b: k for k, b in enumerate(p)} for p in self.pos]
        self.mass = sum(a * (len(row)-1) for row, a in zip(rows, weights))

    def pair(self, w, b):
        k = self.index[w][b]
        assert 0 < k < len(self.rows[w])
        return self.rows[w][k-1:k+1]

    def sites(self, pair):
        return {(w, self.pos[w][k+1]) for w, row in enumerate(self.rows)
                for k in range(len(row)-1) if row[k:k+2] == pair}

    def scores(self, weights, overlap):
        score = Counter()
        for row, weight in zip(self.rows, weights):
            used = {}
            for k, p in enumerate(zip(row, row[1:])):
                if overlap or used.get(p, -1) != k:
                    score[p] += weight
                    used[p] = k + 1
        return score

    def replace(self, pair, weights):
        rows, sites = [], []
        for w, row in enumerate(self.rows):
            out = []
            k = 0
            while k < len(row):
                if row[k:k+2] == pair:
                    sites.append((w, self.pos[w][k+1]))
                    out.append("".join(pair))
                    k += 2
                else:
                    out.append(row[k])
                    k += 1
            rows.append(tuple(out))
        return Stage(rows, weights), sites


class Trace:
    def __init__(self, words, weights, split, overlap, rng, plan=()):
        self.grammar = Grammar(words, split)
        self.weights = weights
        self.cubes = set()
        self.records = {}
        self.states = [Stage([tuple(w) for w in words], weights)]
        self.f, self.fresh, self.sites = [], [], []
        labels = set("".join(words))
        while True:
            before = self.states[-1]
            self.cube_records(before)
            scores = before.scores(weights, overlap)
            f = max(scores.values(), default=0)
            assert not self.f or f <= self.f[-1]
            self.f.append(f)
            if not f:
                break
            i = len(self.fresh)
            pair = (plan[i] if i < len(plan) else
                    rng.choice(sorted(p for p in scores if scores[p] == f)))
            assert scores[pair] == f
            name = "".join(pair)
            assert name not in labels
            labels.add(name)
            after, sites = before.replace(pair, weights)
            assert f <= 2*(before.mass-after.mass) <= 2*f
            self.states.append(after)
            self.fresh.append(name)
            self.sites.append(sites)
        self.special = {i for i, label in enumerate(self.fresh)
                        if any(label in (x*2, x*3) for x in self.cubes)}
        self.common = [self.grammar.intersection(s) for s in self.states]
        self.lost = {}
        for r in range(len(self.fresh)):
            if r not in self.special:
                assert self.f[r] == self.states[r].mass - self.states[r+1].mass
            for u, cuts in self.common[r].items():
                assert self.common[r+1][u] <= cuts
                for b in cuts - self.common[r+1][u]:
                    self.lost[u, b] = r
        stats["special_steps"] += len(self.special)
        stats["steps"] += len(self.fresh)
        stats["histories"] += 1

    def cube_records(self, stage):
        for w, row in enumerate(stage.rows):
            for i, x in enumerate(row[:-2]):
                if row[i:i+3] != (x, x, x):
                    continue
                self.cubes.add(x)
                node, left = self.grammar.join(w, stage.pos[w][i], stage.pos[w][i+3])
                scale = Fraction(1)
                while scale * Fraction(9, 8) <= len(x):
                    scale *= Fraction(9, 8)
                record = node, scale, int(4*left//scale)
                assert self.records.setdefault(record, x) == x
                stats["cube_records"] += 1

    def groups(self, j, u, epsilon):
        phases = []
        for r in range(j):
            if r < u or r in self.special:
                phases.append((r, "single"))
                continue
            low = self.f[r]*j*j < self.states[u].mass
            kind = "low" if low else "regular"
            if (not phases or phases[-1][1] != kind or
                    (not low and self.f[phases[-1][0]] > (1+epsilon)*self.f[r])):
                phases.append((r, kind))
        ends = [s for s, _ in phases[1:]] + [j]
        return {r: (s, end, kind) for (s, kind), end in zip(phases, ends)
                for r in range(s, end)}

    def missed(self, s, r, kind):
        """All copies created at r must induce the same central cut at s."""
        early = self.states[s]
        step = self.states[r]
        covered = set()
        expansions = set()
        for w, b in self.sites[r]:
            i = step.index[w][b]
            lo, hi = step.pos[w][i-1], step.pos[w][i+1]
            l, k, h = (early.index[w][p] for p in (lo, b, hi))
            expansions.add((early.rows[w][l:h], k-l))
            covered.update((w, early.pos[w][q]) for q in range(k-1, k+2))
        (pattern, center), = expansions
        pair = pattern[center-1:center+1]
        all_sites = early.sites(pair)
        stats["central_counts"] += 1
        if kind == "low":
            assert sum(self.weights[w] for w, _ in all_sites) <= 2*self.f[s]
            return all_sites
        assert self.f[s] < 2*self.f[r] and r not in self.special
        unused = all_sites - covered
        assert sum(self.weights[w] for w, _ in unused) <= 2*(self.f[s] - self.f[r])
        return unused

    def pieces(self, j, node, ref, groups):
        u, shift = ref
        row, start = self.grammar.copies[node][0]
        pos = self.states[j].pos[row]
        common = self.common[j]
        pieces = {}
        def include(x):
            return (x in common[node] and shift <= x <= shift + len(u)
                    and x-shift not in common[u])
        lists = [list(z) for good, z in groupby((k-start for k in pos), include) if good]
        assert len(lists) <= 2
        for cuts in lists:
            def phase(b):
                return groups[self.lost[u, b-shift]]
            count = Counter()
            for (s, end, kind), piece in groupby(cuts, phase):
                piece = list(piece)
                count[s] += 1
                assert count[s] <= 2
                assert all(b-shift in self.common[s][u] for b in piece)
                if kind == "single" and len(piece) >= 3:
                    assert s in self.special
                    l = self.states[s].index[row][start+piece[0]]
                    h = self.states[s].index[row][start+piece[-2]]
                    assert len(set(self.states[s].rows[row][l:h])) == 1
                    stats["uniform_pieces"] += 1
                for k, b in enumerate(piece):
                    pieces[b] = (s, end, kind, 0 < k < len(piece)-1)
        return pieces

    def check(self, j, u, epsilon):
        groups = self.groups(j, u, epsilon)
        unused = {}
        for r, (s, _, kind) in groups.items():
            if kind != "single":
                unused[r] = self.missed(s, r, kind)
        charged = set()
        fees = Counter()
        kinds = {}
        pieces = {}
        final = self.states[j]
        for w, positions in enumerate(final.pos):
            for l, b, h in zip(positions, positions[1:], positions[2:]):
                stats["assigned"] += 1
                case, node, ref, cut = self.grammar.stop(w, b, l, h, self.common[j])
                key = node, ref, cut
                actual = final.pair(w, b)
                assert kinds.setdefault(key, actual) == actual
                if case != "list":
                    stats[case] += 1
                    continue
                if (node, ref) not in pieces:
                    pieces[node, ref] = self.pieces(j, node, ref, groups)
                s, end, kind, inside = pieces[node, ref][cut]
                if not inside:
                    stats["piece_ends"] += 1
                    continue
                if kind == "single":
                    assert s in self.special
                    stats["special_interiors"] += 1
                    continue
                child, shift = ref
                r = self.lost[child, cut-shift]
                assert s <= r < end
                assert (w, b) in unused[r]
                assert (w, b) not in charged
                charged.add((w, b))
                fees[r] += self.weights[w]
                stats[kind+"_charges"] += 1
        for r, value in fees.items():
            s, _, kind = groups[r]
            assert value <= 2*(self.f[s] if kind == "low" else self.f[s]-self.f[r])
        assert sum(fees.values()) <= 4*epsilon*self.states[u].mass
        stats["schedules"] += 1


def check_suite():
    rng = Random(942)
    def exercise(words, weights, split, overlap, plan=(), budgets=()):
        run = Trace(words, weights, split, overlap, rng, plan)
        steps = len(run.fresh)
        for j in sorted({2, steps//2, steps-1, *budgets}):
            if not 2 <= j < steps:
                continue
            for u in sorted({0, j//3, j}):
                for e in sorted({Fraction(1, 2), max(Fraction(1, j), Fraction(1, 5))}):
                    run.check(j, u, e)

    for overlap in (False, True):
        for length in (6, 11, 19):
            x = "abcdefghijklmnopqrs"[:length]
            # An intact output shares its rule with a copy whose prefix is consumed.
            words = [x] + ["z"+x[:k] for k in range(1, length+1)]
            weights = [Fraction(1, 3)]*(len(words)-1) + [length*2]
            plan = [("z"+x[:k], x[k]) for k in range(length)]
            exercise(words, weights, lambda n: 1, overlap, plan, [length])
            exercise(words + ["a"*9+"t"], weights + [10**6], lambda n: 1,
                     overlap, budgets=[length+4])

        for m in (10, 17, 34, 73):
            x = "a"*m
            exercise([x, "a"+x, x, x+"b", "b"+x, "c"], [1, 3, 2, 5, 2, 4],
                     lambda n: 1, overlap, budgets=[2, 3])
        for _ in range(30):
            x = "".join(rng.choice("aabc") for _ in range(rng.randrange(7, 26)))
            words = [x, "a"+x, "a"+x+x, x+"a", x, x[1:], "cc"]
            weights = [Fraction(rng.randrange(1, 12), rng.randrange(1, 6)) for _ in words]
            exercise(words, weights, rng.choice((lambda n: 1, lambda n: n//2)),
                     overlap)
    for key, value in sorted(stats.items()):
        print(key, value)
    assert all(stats[k] for k in ("regular_charges", "special_interiors",
                                  "uniform_pieces", "cube_records"))


if __name__ == "__main__":
    check_suite()
