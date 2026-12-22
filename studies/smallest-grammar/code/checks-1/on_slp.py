"""Run the sampled grammar construction directly over an input grammar.

The input and output use the ordinary, acyclic format of sgp.py.
No array is indexed by the length of the expanded input. The original
grammar is also a candidate, so the default never increases its cost.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from math import factorial
from typing import NamedTuple
import argparse
import json
from pathlib import Path

import sgp


def inspect_input(rules):
    if not rules:
        raise ValueError("expected a nonempty list of rules")
    lengths = []
    used, letters = set(), set()
    for j, row in enumerate(rules):
        length = 0
        if not row:
            raise ValueError("empty production")
        for x in row:
            if type(x) is not int or x >= j:
                raise ValueError("only integer terminals and strictly earlier references are allowed")
            if x < 0:
                letters.add(-1-x)
                length += 1
            else:
                length += lengths[x]
                used.add(x)
        lengths.append(length)
    if used != set(range(len(rules)-1)):
        raise ValueError("remove unused rules before running the compressed version")
    return lengths[-1], {x:1 for x in sorted(letters)}


def references(rules):
    return sum(x >= 0 for row in rules for x in row)


def symbol_table():
    ids = {}
    def number(t):
        return -1-ids.setdefault(t, len(ids))
    return number, ids


def _runs(rules, sizes, u):
    """Expose each maximal boundary run as a single pair before renaming."""
    pop, output = [], []
    assign, labels = symbol_table()
    for j, row in enumerate(rules):
        items = []
        for x in row:
            # A nonnegative item is a reference to an already sealed core.
            for item in (pop[x] if x >= 0 else ((-x-1,1),)):
                if (isinstance(item,tuple) and items and isinstance(items[-1],tuple)
                        and item[0] == items[-1][0] and sizes[item[0]] <= u):
                    items[-1] = item[0], item[1] + items[-1][1]
                else:
                    items.append(item)
        pre, suf = [], []
        if j != len(rules)-1:
            if items and isinstance(items[0],tuple) and sizes[items[0][0]] <= u:
                pre = items[:1]
                items = items[1:]
            if items and isinstance(items[-1],tuple) and sizes[items[-1][0]] <= u:
                suf = items[-1:]
                items = items[:-1]
        mid = []
        if items:
            mid.append(len(output))
            output.append(tuple(x if type(x) is int else assign(x) for x in items))
        pop.append(pre+mid+suf)
    lengths = {index:sizes[x]*k for (x,k),index in labels.items()}
    return output, list(labels), lengths


def _contexts(rules, w):
    left, right, length = [], [], []
    occ = [0]*len(rules)
    occ[-1] = 1
    for row in rules:
        l, r, total = (), (), 0
        for x in row:
            total += length[x] if x >= 0 else 1
            if len(l) < w:
                l = (l + (left[x] if x >= 0 else (-1-x,)))[:w]
            r = (r + (right[x] if x >= 0 else (-1-x,)))[-w:]
        left.append(l)
        right.append(r)
        length.append(total)
    for j in range(len(rules)-1,-1,-1):
        assert occ[j] > 0
        for x in rules[j]:
            if x >= 0:
                occ[x] += occ[j]
    return left, right, length, occ


def _multiplicities(rules, active, w, context):
    left, right, _, occ = context
    result = Counter()
    for j, row in enumerate(rules):
        tail = ()
        for x in reversed(row):
            prefix = left[x] if x >= 0 else (-x-1,)
            suffix = right[x] if x >= 0 else (-x-1,)
            # Each start belongs to this one immediate component. Its first
            # crossed seam is just to the right of that component.
            for m in range(1, min(len(suffix),w-1)+1):
                if suffix[-m] not in active:
                    break
                for h in range(1,min(w-m,len(tail))+1):
                    if tail[h-1] not in active:
                        break
                    if h+m >= 3:
                        result[suffix[-m:]+tail[:h]] += occ[j]
            tail = (prefix+tail)[:w]
    return result


def _ranking(active, counts, n, w):
    penalty = 4*n*w**4
    constraints = Counter()
    for t, multiplicity in counts.items():
        h = (len(t)+1)//2
        weight = penalty * multiplicity if len(t) == w else len(t)**3
        for p in (t[:h], t[-h:][::-1]):
            if len(set(p)) == h:
                constraints[p] += weight
    rank, expected, value = sgp.order_from_tests(sorted(active), constraints)
    assert value <= expected < penalty
    return rank


def _cut(x, y, z, active, rank):
    return x not in active or y not in active or (z in active and rank[x] > rank[y] < rank[z])


def _groups(rules, sizes, u, w, n, *, audit=None):
    active = {x for x in sizes if sizes[x] <= u}
    context = _contexts(rules,w+3)
    counts = _multiplicities(rules,active,w,context)
    rank = _ranking(active,counts,n,w)
    if audit is not None:
        audit(rules,active,rank,counts,w)
    left, right, length, _ = context
    assign, labels = symbol_table()
    pop, output, head = [], [], []
    for j, row in enumerate(rules):
        exposed = []
        for x in row:
            if x < 0:
                exposed.append(x)
            else:
                exposed.extend(pop[x])
        lp = rp = 0
        if j != len(rules)-1:
            lctx, rctx = left[j],right[j]
            start = next((i for i in range(1,len(lctx)-1)
                          if _cut(*lctx[i-1:i+2],active,rank)), None)
            last = next((i for i in range(len(rctx)-2,0,-1)
                         if _cut(*rctx[i-1:i+2],active,rank)), None)
            if start is None:
                assert last is None and len(lctx) == length[j]
                lp = length[j]
            else:
                assert last is not None
                lp, rp = start, len(rctx)-last
            assert lp+rp <= len(exposed)
        stop = len(exposed)-rp
        pre, core, suf = exposed[:lp],exposed[lp:stop],exposed[stop:]
        assert all(x < 0 for x in pre+suf)
        if not core:
            pop.append(pre+suf)
            continue
        shrunk = []
        i = 0
        while i < len(core):
            if core[i] >= 0:
                shrunk.append(core[i])
                i += 1
                continue
            a = i
            while i < len(core) and core[i] < 0:
                i += 1
            # A cut just before the final symbol of a literal stretch depends
            # on the first ungrouped symbol immediately after the stretch.
            nxt = head[core[i]] if i < len(core) else (-1-suf[0] if suf else None)
            plain = tuple(-1-x for x in core[a:i]) + (nxt,)
            start = 0
            for pos in range(1,len(plain)):
                if pos == len(plain)-1 or _cut(*plain[pos-1:pos+2],active,rank):
                    assert pos-start < w
                    shrunk.append(assign(plain[start:pos]))
                    start = pos
        pop.append(pre + [len(output)] + suf)
        head.append(head[core[0]] if core[0] >= 0 else -1-core[0])
        output.append(tuple(shrunk))
    lengths = {index:sum(sizes[x] for x in row) for row,index in labels.items()}
    return output, list(labels), lengths


class Layer(NamedTuple):
    runs: list
    groups: list
    sizes: dict
    top: tuple | None


def _top(rules):
    left, _, size, _ = _contexts(rules,18)
    assert size[-1] <= 18 and len(left[-1]) == size[-1]
    return left[-1]


def _grammar(letters, layers, b, J, budget):
    builder = sgp.Builder()
    radix = (3**b + 2**b - 1) // 2**b
    names = {x:-1-x for x in letters}
    for lo in range(0,J,b):
        hi = lo+b
        high = 3**(hi+b)//2**(hi+b)
        small, out, requests, bases = {}, {}, {}, {}

        def atoms(level, x):
            if level == lo:
                yield x
                return
            for item in layers[level-1].groups[x]:
                y,k = layers[level-1].runs[item]
                for _ in range(k):
                    yield from atoms(level-1,y)

        for label, length in layers[hi-1].sizes.items():
            index = label
            for j in range(hi-1,lo-1,-1):
                row = layers[j].groups[index]
                if len(row) > 1:
                    kind = "group"
                    break
                index,k = layers[j].runs[row[0]]
                if k > 1:
                    kind = "run"
                    break
            else:
                out[label] = names[index]
                continue
            if length <= high:
                small[label] = tuple(atoms(hi,label))
            elif kind == "group":
                out[label] = builder.add((names[u] for u in atoms(hi,label)), "group")
            else:
                key = (j,index)
                if key not in requests:
                    requests[key] = []
                    bases[key] = builder.add((names[u] for u in atoms(j,index)), "base")
                requests[key].append((label,k))
        for key, rows in requests.items():
            tab = sgp._powers(builder,bases[key],max(k for x,k in rows),radix)
            for label,k in rows:
                digits = []
                while k:
                    k, d = divmod(k,radix)
                    digits.append(d)
                out[label] = builder.add((tab[h][d] for h,d in enumerate(digits) if d), "run")
        built, _ = sgp._short(builder,small,names,budget)
        names = out
        names.update(built)
    top = layers[hi-1].top if J else (next(iter(letters)),)
    root = builder.add((names[x] for x in top), "root")
    if root < 0:
        root = builder.add((root,), "root",force=True)
    return builder.prune(root)


@dataclass
class Recompressed:
    rules: list
    n: int
    b: int
    layers: int
    peak_rhs: int
    window: int

    @property
    def cost(self):
        return sum(map(len,self.rules))


def recompress(rules, *, budget=300, accept_original=True, audit=None, compare=None):
    original = [tuple(row) for row in rules]
    n, letters = inspect_input(original)
    U = 1 + (n-1).bit_length()
    max_b = 4
    while 3**(10*(max_b+1)) <= U*2**(10*(max_b+1)):
        max_b += 1
    strides = list(range(2,max_b+1))
    w = 8
    while factorial(w//2) < 64*n*n*w**4 or w*2**max_b < 3**max_b:
        w += 2
    J = 0
    while 3**J < n * 2**J:
        J += 1
    last = max(((J+b-1)//b)*b for b in strides)
    current = original
    sizes = letters
    layers = []
    refs, peak = references(original), sum(map(len, original))
    for j in range(last):
        u = 3**j // 2**j
        interim, runs, rsizes = _runs(current,sizes,u)
        after, groups, nsizes = _groups(interim,rsizes,u,w,n,audit=audit)
        if compare is not None:
            compare(j,u,current,sizes,interim,runs,after,groups)
        assert references(after) <= references(interim) <= refs
        peak = max(peak,sum(map(len,interim)),sum(map(len,after)))
        layers.append(Layer(runs,groups,nsizes,_top(after) if j+1 >= J else None))
        current, sizes = after, nsizes
    best, chosen = (original,0) if accept_original else (None,None)
    for b in strides:
        out = _grammar(letters,layers,b,J,budget)
        if best is None or sum(map(len,out)) < sum(map(len,best)):
            best, chosen = out,b
    return Recompressed(best,n,chosen,last,peak,w)


def main():
    parser = argparse.ArgumentParser(description="Recompress an ordinary acyclic grammar without expanding it.")
    parser.add_argument("file", type=Path, help="JSON containing a 'rules' array, as emitted by sgp.py")
    args = parser.parse_args()
    data = json.loads(args.file.read_text(encoding="utf-8-sig"))
    out = recompress(data["rules"])
    print(json.dumps({"rules":out.rules,"n":out.n,"b":out.b,"cost":out.cost}))


if __name__ == "__main__":
    main()
