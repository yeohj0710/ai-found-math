"""Small exact-integer versions of the proof constructions."""

from collections import defaultdict
from itertools import combinations, permutations
from random import Random
from pathlib import Path
import argparse
import json

from hierarchy import Tree, fixed


class Builder:
    def __init__(self):
        self.parent = []
        self.key = []

    def add(self, parent, key):
        v = len(self.key)
        self.parent.append(parent)
        self.key.append(key)
        return v

    def path(self, root, keys):
        vertices = []
        for val in keys:
            root = self.add(root, val)
            vertices.append(root)
        return vertices

    def build(self):
        assert len(set(self.key)) == len(self.key)
        return Tree(self.parent, self.key)


def endpoint_order(out, x, y):
    """Return 0 when one membership path is a prefix of the other."""
    a, b = out.last[x], out.last[y]
    if out.b.above(a, b) or out.b.above(b, a):
        return 0
    return -1 if out.b.tin[a] < out.b.tin[b] else 1


def arm_test():
    r, k = 5, 3
    decisions = set()
    recovered = set()
    for permutation in permutations(range(r)):
        g = Builder()
        top = g.path(-1, range(r))
        arms = [
            g.path(top[i], range(r + j * k, r + (j + 1) * k))
            for i, j in enumerate(permutation)
        ]
        out, _ = fixed(g.build(), k, bits=1)
        recovered_ranks = [0] * r
        for i, j in combinations(range(r), 2):
            evidence = {endpoint_order(out, x, y) for x in arms[i] for y in arms[j]}
            evidence.discard(0)
            assert len(evidence) == 1
            loser = i if 1 in evidence else j
            recovered_ranks[loser] += 1
        assert tuple(recovered_ranks) == permutation
        recovered.add(tuple(recovered_ranks))
        decisions.add(tuple(tuple(sorted(out.members(a))) for a in out.active))
    assert len(decisions) == len(recovered) == 120
    return len(decisions)


def comb(seed, L, H, k):
    N = 2**L
    unit = 12 * (k + 1)
    rng = Random(seed)
    g = Builder()
    A = (N - 2) // k + 1
    prefix = g.path(-1, (r * unit for r in range(A)))
    spine = g.path(prefix[-1], ((A + i) * unit for i in range(N)))
    paid_paths = [
        g.path(prefix[r], ((A + r * k) * unit + step for step in range(1, k + 1)))
        for r in range(A)
    ]
    leaves = {}
    for scale in range(H):
        h = L - H - 1 + scale
        S = 2**h
        assert S % H == 0 and S >= k
        for base in range(0, N, 4 * S):
            origins = range(base + scale, base + S, H)
            slots = list(range(base + 2 * S + scale, base + 3 * S, H))
            rng.shuffle(slots)
            for i, j in zip(origins, slots):
                w = g.add(spine[i], (A + j) * unit + unit // 2)
                assert i not in leaves
                leaves[i] = (w, j, h)
    assert len(leaves) == N // 4
    return g.build(), spine, leaves, paid_paths


def inspect_comb(seed, k):
    tree, spine, leaves, paths = comb(seed, 10, 4, k)
    out, _ = fixed(tree, k, bits=3)
    index = {v: i for i, v in enumerate(spine)}
    intervals, split = {}, {}
    for x in out.active:
        part = sorted(index[v] for v in out.members(x) if v in index)
        if part:
            assert len(part) == part[-1] - part[0] + 1
        intervals[x] = part
    for i, (w, j, h) in leaves.items():
        x = out.root
        while True:
            left = next(z for z in out.children[x] if out.has(z, spine[i]))
            right = next(z for z in out.children[x] if out.has(z, w))
            if left == right:
                x = left
                continue
            children = out.children[x]
            assert children.index(left) < children.index(right)
            before = [z for z in children[: children.index(right)] if intervals[z]]
            p = intervals[before[-1]][-1]
            tail = intervals[right]
            assert p <= j <= (tail[-1] if tail else p)
            if tail:
                assert p + 1 == tail[0]
                assert j <= tail[0] + 2 ** (h + 2) - 1
            split[i] = right
            break
    tested = paid = 0
    for q in range(4):
        by = defaultdict(list)
        H = 4
        for i, Y in split.items():
            h = leaves[i][2]
            b = len(intervals[Y])
            if b >= 2 ** (h - q):
                by[Y, h].append(i)
            else:
                slots = [
                    v
                    for v in range(len(spine))
                    if v % H == leaves[i][1] % H
                    and (leaves[i][1] // 2 ** (h + 2) == v // 2 ** (h + 2))
                    and (v // 2**h) % 4 == 2
                ]
                if b:
                    lo, hi = intervals[Y][0] - 1, intervals[Y][-1]
                    assert sum(lo <= v <= hi for v in slots) * H <= b + 2 * H
                else:
                    assert len(slots) > 0
        for (Y, h), origins in by.items():
            b = len(intervals[Y])
            assert len(origins) * H <= min(b, 2 ** (h + 2)) + 2 * H
            tested += 1
        for Y in set(t[0] for t in by):
            part = intervals[Y]
            b = len(part)
            count = sum(len(many) for (z, h), many in by.items() if z == Y)
            assert count * H <= (q + 9) * b + 2 * H**2
            total = 0
            for r, path in enumerate(paths):
                if part[0] <= r * k and r * k + 1 <= part[-1]:
                    assert all(out.has(Y, v) for v in path)
                    assert not out.has(Y, tree.parent[path[0]])
                    total += k
            if b >= 8 * k:
                assert total * 2 >= b
                paid += 1
    return len(split), tested, paid


def run():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true", help="compare with expected.json")
    args = parser.parse_args()
    counts = {"arm_permutations": arm_test(), "spines": []}
    for k in (2, 4, 8):
        seed = 5201 + k
        a, b, c = inspect_comb(seed, k)
        counts["spines"].append(
            dict(k=k, seed=seed, separations=a, list_bounds=b, long_intervals=c)
        )
    if args.verify:
        saved = json.loads(Path(__file__).with_name("expected.json").read_text("utf8"))
        assert counts == saved, (counts, saved)
        print("All checks passed. Results match expected.json.")
    else:
        print(json.dumps(counts, sort_keys=True, indent=2))


if __name__ == "__main__":
    run()
