"""Deterministic reference implementation for an ordinary straight-line grammar.

Alphabet symbols are nonnegative Python ints. A terminal c becomes -1-c.
A nonnegative grammar entry points to a strictly earlier rule. The last
rule is the start. Cost is the sum of all right-side lengths. This version
favors transparent checks over the RAM running time in the manuscript.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
import json
from math import factorial
from pathlib import Path
from typing import NamedTuple

Word = tuple[int, ...]


def suffixes(a: Word) -> list[int]:
    """Prefix doubling. The linear-time version uses an integer suffix array."""
    n = len(a)
    if not n:
        return []
    sa = list(range(n))
    ranks = list(a)
    gap = 1
    while gap < n:
        keys = [(ranks[i], ranks[i + gap] if i + gap < n else -1) for i in sa]
        pairs = sorted(zip(keys, sa))
        sa = [i for _, i in pairs]
        previous = None
        rank = -1
        for key, i in pairs:
            rank += int(key != previous)
            ranks[i] = rank
            previous = key
        if rank == n - 1:
            break
        gap *= 2
    return sa


def substring_complexity(a: Word, sa=None) -> Fraction:
    """Maximum over k of the number of distinct k-mers divided by k."""
    n = len(a)
    sa = suffixes(a) if sa is None else sa
    inv = [0]*n
    for r, i in enumerate(sa):
        inv[i] = r
    hist = [0]*(n+1)
    h = 0
    for i, r in enumerate(inv):
        if r == 0:
            h = 0
            continue
        j = sa[r-1]
        while max(i,j)+h < n and a[i+h] == a[j+h]:
            h += 1
        hist[h] += 1
        h = max(0, h-1)
    d, delta = 0, Fraction(0)
    for k in range(n,0,-1):
        d += 1 - hist[k]
        if d * delta.denominator > k * delta.numerator:
            delta = Fraction(d,k)
    return delta


def previous_phrases(a: Word, sa=None) -> list[int]:
    """Overlapping greedy phrase ends for diagnostics. They do not guide the parse."""
    n = len(a)
    sa = suffixes(a) if sa is None else sa

    def neighbors(order):
        result = [-1] * n
        stack = []
        for i in order:
            while stack and stack[-1] > i:
                stack.pop()
            if stack:
                result[i] = stack[-1]
            stack.append(i)
        return result

    left, right = neighbors(sa), neighbors(reversed(sa))
    ends = []
    i = 0
    while i < n:
        length = 1
        for p in (left[i], right[i]):
            if p >= 0:
                h = 0
                while i + h < n and a[p + h] == a[i + h]:
                    h += 1
                length = max(length, h)
        i += length
        ends.append(i)
    return ends


class Block(NamedTuple):
    start: int
    end: int
    label: int

    @property
    def size(self) -> int:
        return self.end - self.start


class Merge(NamedTuple):
    kind: str
    step: int
    arity: int
    base: int = -1
    period: int = 0


@dataclass
class Step:
    j: int
    before: list[Block]
    interim: list[Block]
    after: list[Block]
    order: dict[int, int]
    merged: dict[tuple[int, int], Merge]
    expected: Fraction
    realized: int
    cutoff: int
    limit: int


@dataclass
class Transition:
    lo: int
    hi: int
    rows: dict[int, Word]
    # Descriptions of long nonsingleton merges and lengths in characters.
    long: dict[int, tuple[Merge, int]]
    missed: list[Word]
    budget: int
    cost: dict[str, int]


@dataclass
class Result:
    rules: list[Word]
    z: int
    delta: Fraction
    b: int
    unpruned_cost: int
    steps: list[Step]
    transitions: list[Transition]
    top: list[Block]

    @property
    def cost(self) -> int:
        return sum(map(len, self.rules))


def _tests(chunks: list[Word], k0: int, w: int) -> Counter:
    """Order constraints for distinct tuples below w and occurrences at w."""
    counts = Counter()
    for row in chunks:
        for k in range(k0, min(w, len(row)) + 1):
            for i in range(len(row) - k + 1):
                t = row[i:i + k]
                if k == w:
                    counts[t] += k**3
                else:
                    counts[t] = k**3
    events = Counter()
    for t, weight in counts.items():
        h = (len(t) + 1) // 2
        for pattern in (t[:h], t[-h:][::-1]):
            if len(set(pattern)) == h:
                events[pattern] += weight
    return events


def _order(chunks: list[Word], k0: int, w: int):
    """Choose successive minima with nonpositive change in expectation."""
    events = _tests(chunks, k0, w)
    alphabet = dict.fromkeys(x for row in chunks for x in row)
    return order_from_tests(alphabet, events)


def order_from_tests(alphabet, events):
    """Use an explicit incidence list. Each event is one ordered list of symbols."""
    h = max((len(t) for t in events), default=1)
    unit = factorial(h)
    expected = sum(v * (unit // factorial(len(t))) for t, v in events.items())
    delta = dict.fromkeys(alphabet, 0)
    incident = defaultdict(list)
    live = {}
    stack = []

    def change(t, q):
        # q is the signed conditional contribution in units of 1 / unit.
        for x in t:
            delta[x] -= q
        delta[t[0]] += len(t) * q
        for x in t:
            if delta[x] <= 0:
                stack.append(x)

    for t, v in events.items():
        if len(t) < 2:
            continue
        index = len(live)
        q = v * (unit // factorial(len(t)))
        live[index] = t, q
        for x in t:
            incident[x].append(index)
        change(t, q)
    stack.extend(x for x in delta if delta[x] <= 0)
    rank = {}
    while len(rank) < len(alphabet):
        while stack and (stack[-1] in rank or delta[stack[-1]] > 0):
            stack.pop()
        if not stack:
            raise AssertionError("missing nonpositive conditional change")
        x = stack.pop()
        rank[x] = len(rank)
        for index in incident[x]:
            if index not in live:
                continue
            t, q = live.pop(index)
            change(t, -q)
            if t[0] == x and len(t) > 2:
                q *= len(t)
                live[index] = t[1:], q
                change(t[1:], q)
    realized = sum(v for t, v in events.items()
                   if all(rank[x] < rank[y] for x, y in zip(t, t[1:])))
    assert unit * realized <= expected
    return rank, Fraction(expected, unit), realized


def _coarsen(before: list[Block], cuts: list[int], j: int, kind: str, merged):
    ids = {}
    after = []
    for l, r in zip(cuts, cuts[1:]):
        a, b = before[l].start, before[r - 1].end
        row = tuple(x.label for x in before[l:r])
        after.append(Block(a, b, ids.setdefault(row, len(ids))))
        if r - l > 1:
            merged[a, b] = (Merge(kind, j, r - l, row[0], before[l].size)
                            if kind == "run" else Merge(kind, j, r - l))
    return after


def _step(before: list[Block], j: int, k0: int, w: int) -> Step:
    u = 3**j // 2**j
    merged = {}
    cuts = [0]
    for i in range(1, len(before)):
        x, y = before[i - 1], before[i]
        if x.size > u or y.size > u or x.label != y.label:
            cuts.append(i)
    cuts.append(len(before))
    interim = _coarsen(before, cuts, j, "run", merged)
    chunks = []
    cuts = [0]
    i = 0
    while i < len(interim):
        if interim[i].size > u:
            i += 1
        else:
            k = i
            while i < len(interim) and interim[i].size <= u:
                i += 1
            chunks.append(tuple(x.label for x in interim[k:i]))
        cuts.append(i)
    order, mean, value = _order(chunks, k0, w)
    stops = [0]
    for l, r in zip(cuts, cuts[1:]):
        for i in range(l + 1, r - 1):
            if order[interim[i - 1].label] > order[interim[i].label] < order[interim[i + 1].label]:
                stops.append(i)
        stops.append(r)
    after = _coarsen(interim, stops, j, "group", merged)
    return Step(j, before, interim, after, order, merged, mean, value, k0, w)


class Builder:
    def __init__(self):
        self.rules = []
        self.costs = Counter()

    def add(self, row, kind, force=False):
        t = tuple(row)
        if not t:
            raise ValueError("empty right side")
        if len(t) == 1 and not force:
            return t[0]
        i = len(self.rules)
        assert all(x < i for x in t)
        self.rules.append(t)
        self.costs[kind] += len(t)
        return i

    def prune(self, root):
        used = {root}
        for i in range(root, -1, -1):
            if i in used:
                used.update(x for x in self.rules[i] if x >= 0)
        ids = {}
        final = []
        for i in range(root + 1):
            if i in used:
                ids[i] = len(final)
                final.append(tuple(ids[x] if x >= 0 else x for x in self.rules[i]))
        return final


def _parse(row, names, installed):
    """Shortest path in the graph of matched factors. Edges are encoded rules."""
    n = len(row)
    dist = [0] + [n + 1] * n
    link = [None] * (n + 1)
    for i, c in enumerate(row):
        for j in range(i + 1, n + 1):
            ref = names[c] if j == i + 1 else installed.get(row[i:j])
            if ref is None:
                break  # the installed set is closed under contiguous factors
            if dist[j] > dist[i] + 1:
                dist[j], link[j] = dist[i] + 1, (i, ref)
    result = []
    j = n
    while j:
        j, ref = link[j]
        result.append(ref)
    return result[::-1]


def _short(builder, rows, names, budget):
    installed = {}
    assigned = {}
    misses = []
    for y, row in rows.items():
        parsed = _parse(row, names, installed)
        if len(parsed) <= budget:
            assigned[y] = builder.add(parsed, "parsed")
        else:
            misses.append(row)
            for i, c in enumerate(row):
                prefix = names[c]
                for j in range(i + 2, len(row) + 1):
                    t = row[i:j]
                    if t not in installed:
                        installed[t] = builder.add((prefix, names[t[-1]]), "installed")
                    prefix = installed[t]
            assigned[y] = installed[row]
    return assigned, misses


def _powers(builder, base, largest, radix):
    """Table of ordinary rules for powers a * radix**r. No power operation in output."""
    tables = []
    while largest:
        row = [None, base]
        for i in range(2, min(largest, radix) + 1):
            row.append(builder.add((row[-1], base), "tables"))
        tables.append(row)
        largest //= radix
        if largest:
            base = row[radix]
    return tables


def _transition(builder, names, steps, radix, budget):
    oldcost = builder.costs.copy()
    lo, hi = steps[0].j, steps[-1].j + 1
    fine, coarse = steps[0].before, steps[-1].after
    high = 3**(2 * hi - lo) // 2**(2 * hi - lo)
    index = {x.start: i for i, x in enumerate(fine)}
    index[fine[-1].end] = len(fine)
    events = {key: m for step in steps for key, m in step.merged.items()}
    distinct = {}
    for x in coarse:
        distinct.setdefault(x.label, x)
    rows = {}
    long = {}
    assigned = {}
    requests = defaultdict(list)
    bases = {}
    for y, x in distinct.items():
        a, b = index[x.start], index[x.end]
        if b == a + 1:
            assigned[y] = names[fine[a].label]
        elif x.size <= high:
            rows[y] = tuple(v.label for v in fine[a:b])
        else:
            m = events[x.start, x.end]
            long[y] = m, x.size
            if m.kind == "group":
                assigned[y] = builder.add((names[v.label] for v in fine[a:b]), "groups")
            else:
                key = m.step, m.base
                requests[key].append((y, m.arity))
                if key not in bases:
                    end = index[x.start + m.period]
                    bases[key] = builder.add((names[v.label] for v in fine[a:end]), "bases")
    for key, lst in requests.items():
        tab = _powers(builder, bases[key], max(k for _, k in lst), radix)
        for y, k in lst:
            digits = []
            i = 0
            while k:
                k, d = divmod(k, radix)
                if d:
                    digits.append(tab[i][d])
                i += 1
            assigned[y] = builder.add(digits, "digits")
    extra, missed = _short(builder, rows, names, budget)
    assigned.update(extra)
    assert set(assigned) == set(distinct)
    return assigned, Transition(lo, hi, rows, long, missed, budget, dict(builder.costs - oldcost))


def _emit(a, z, delta, b, budget, keep, steps) -> Result:
    radix = (3**b + 2**b - 1) // 2**b
    builder = Builder()
    transitions = []
    names = {c: -1 - c for c in a}
    for j in range(0,len(steps),b):
        names, tr = _transition(builder, names, steps[j:j+b], radix, budget)
        if keep:
            transitions.append(tr)
    blocks = steps[-1].after if steps else [Block(0,1,a[0])]
    root = builder.add((names[x.label] for x in blocks), "start")
    if root < 0:
        root = builder.add((root,), "start", force=True)
    rules = builder.prune(root)
    return Result(rules, z, delta, b, sum(builder.costs.values()), steps if keep else [],
                  transitions, blocks)


def compress(data, *, b=None, budget=300, keep=False, literal=True) -> Result:
    """Build an ordinary grammar. The defaults implement the approximation.

    keep saves the winning construction trace. Optional b tests a single stride.
    Testing smaller parse budgets exercises the dictionary installation code.
    """
    a = tuple(data)
    n = len(a)
    if not n or any(not isinstance(x, int) or x < 0 for x in a):
        raise ValueError("expected a nonempty word of nonnegative integers")
    if budget < 1:
        raise ValueError("budget must be positive")
    sa = suffixes(a)
    delta = substring_complexity(a,sa)
    z = len(previous_phrases(a,sa))
    d = (delta.numerator + delta.denominator - 1) // delta.denominator
    L = 1 + ((n - 1) // d).bit_length()
    w = 4 * L + 4
    if b is None:
        m = 4
        while 3**(10 * (m+1)) <= L * 2**(10 * (m+1)):
            m += 1
        strides = list(range(2,m+1))
    elif isinstance(b,int) and b >= 2:
        strides = [b]
    else:
        raise ValueError("b must be an integer >= 2")
    J = 0
    while 3**J < n * 2**J:
        J += 1
    end = {b: ((J+b-1)//b)*b for b in strides}
    history = []
    blocks = [Block(i, i+1, c) for i,c in enumerate(a)]
    for j in range(max(end.values())):
        step = _step(blocks,j,3,w)
        history.append(step)
        blocks = step.after
    result = min((_emit(a,z,delta,b,budget,keep,history[:end[b]]) for b in strides),
                 key=lambda t:(t.cost, t.unpruned_cost, t.b))
    if literal and result.cost > n:
        result.rules = [tuple(-1 - c for c in a)]
    return result


def main():
    p = argparse.ArgumentParser(description="Write a grammar for a nonempty byte string as JSON on stdout.")
    p.add_argument("file", type=Path)
    args = p.parse_args()
    result = compress(args.file.read_bytes())
    print(json.dumps({"rules": result.rules, "cost": result.cost, "z": result.z,
                      "delta": str(result.delta), "b": result.b}))


if __name__ == "__main__":
    main()
