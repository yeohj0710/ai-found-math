"""Reference implementations of the ordered hierarchies.

Keys are exact integers in the tests. The construction uses their order.
Python's containers are for checking identities, not for timing the RAM bounds.
"""

from bisect import bisect_right
from dataclasses import dataclass
from math import isqrt


def ceil_log(x):
    return (x - 1).bit_length()


class Tree:
    """A rooted out-tree. The root has parent -1."""

    def __init__(self, parent, key):
        self.parent = list(parent)
        self.key = list(key)
        self.n = n = len(key)
        assert len(parent) == n and n
        self.child = [[] for _ in key]
        assert self.parent.count(-1) == 1
        self.root = self.parent.index(-1)
        for v, u in enumerate(parent):
            if v != self.root:
                assert 0 <= u < n and key[u] < key[v]
                self.child[u].append(v)
        self.pre = []
        todo = [self.root]
        while todo:
            u = todo.pop()
            self.pre.append(u)
            todo.extend(reversed(self.child[u]))
        assert len(self.pre) == n

    def separators(self, k):
        size = [1] * self.n
        marked = set()
        for v in reversed(self.pre):
            if size[v] >= k:
                marked.add(v)
            elif self.parent[v] != -1:
                size[self.parent[v]] += size[v]
        return marked

    def closure(self, marked):
        out = set(marked)
        below = [False] * self.n
        for x in reversed(self.pre):
            branches = sum(below[y] for y in self.child[x])
            if branches >= 2:
                out.add(x)
            below[x] = x in out or branches > 0
        return out

    def routes(self, marked):
        """Yield unmarked vertices and path extrema to adjacent marks.

        Traverse side branches when their attachment to a chain is known.
        Record the path minimum at the attachment and maximum at an endpoint.
        """
        down = [None] * self.n
        for x in reversed(self.pre):
            if x in marked:
                down[x] = x
            else:
                below = [down[z] for z in self.child[x] if down[z] is not None]
                assert len(below) <= 1
                if below:
                    down[x] = below[0]
        attached = [[] for _ in self.key]
        upper = [None] * self.n
        junction = [None] * self.n
        for x in self.pre:
            if x in marked:
                upper[x] = x
                continue
            if x != self.root:
                upper[x] = upper[self.parent[x]]
            if down[x] is not None:
                junction[x] = x
            elif x != self.root and self.parent[x] not in marked:
                junction[x] = junction[self.parent[x]]
            b = junction[x]
            if b is not None:
                attached[b].append(x)
        records = [[] for _ in self.key]
        for x, p in enumerate(upper):
            if x not in marked and p is not None:
                records[x].append((p, p, x))
        for b in self.pre:
            for x in attached[b]:
                q = down[b]
                high = x if self.key[x] > self.key[q] else q
                records[x].append((q, b, high))
                yield x, records[x]
        for x in self.pre:
            if x not in marked and junction[x] is None:
                assert records[x]
                yield x, records[x]


@dataclass
class Node:
    first: int
    stop: int
    parent: int = -1
    depth: int = 0
    children: tuple = ()
    cuts: tuple = ()
    terminal: bool = False
    ordinary_level: int = -1
    column: int = -1


class Intervals:
    """Sorted marks induce an interval tree, including potential empty leaves."""

    def __init__(self, tree, marks, bits):
        self.tree = tree
        self.marks = sorted(marks, key=tree.key.__getitem__)
        self.ord = {v: i for i, v in enumerate(self.marks)}
        self.bits = bits
        self.nodes = []
        self.level = []
        self.equal = {}

        def node(first, stop, terminal=False):
            self.nodes.append(Node(first, stop, terminal=terminal))
            return len(self.nodes) - 1

        def link(x, children, cuts):
            u = self.nodes[x]
            u.children = tuple(children)
            u.cuts = tuple(cuts)
            for y in children:
                self.nodes[y].parent = x

        def threshold(b):
            return tree.key[self.marks[self.nodes[b].first]]

        row = []
        for j, mark in enumerate(self.marks):
            v = node(j, j + 1)
            kids = [node(j, j + 1, True) for _ in range(3)]
            link(v, kids, (tree.key[mark],))
            self.equal[mark] = kids[1]
            row.append(v)
        self.level.append(row)
        B = 1 << bits
        while len(row) > 1:
            new = []
            for a in range(0, len(row), B):
                block = row[a : a + B]
                lo = self.nodes[block[0]].first
                hi = self.nodes[block[-1]].stop
                v = node(lo, hi)
                new.append(v)
                link(v, block, [threshold(b) for b in block[1:]])
            row = new
            self.level.append(row)
        self.root = row[0]
        self.level.reverse()
        self.h = len(self.level) - 1
        for i, row in enumerate(self.level):
            for j, a in enumerate(row):
                self.nodes[a].ordinary_level = i
                self.nodes[a].column = j

        self.pre = []
        self.tin = [0] * len(self.nodes)
        self.tout = [0] * len(self.nodes)
        stack = [(self.root, True)]
        while stack:
            a, entering = stack.pop()
            if entering:
                self.tin[a] = len(self.pre)
                self.pre.append(a)
                stack.append((a, False))
                for b in reversed(self.nodes[a].children):
                    self.nodes[b].depth = self.nodes[a].depth + 1
                    stack.append((b, True))
            else:
                self.tout[a] = len(self.pre)

    def contains_path(self, a, lo, hi):
        u = self.nodes[a]
        assert not u.terminal
        key = self.tree.key
        return (not u.first or key[self.marks[u.first]] <= key[lo]) and (
            u.stop == len(self.marks) or key[hi] < key[self.marks[u.stop]]
        )

    def branch(self, a, x):
        u = self.nodes[a]
        assert not u.terminal
        key = self.tree.key[x]
        if u.ordinary_level == self.h:
            (pivot,) = u.cuts
            ix = 0 if key < pivot else 1 if key == pivot else 2
        else:
            ix = bisect_right(u.cuts, key)
        return u.children[ix]

    def mark_node(self, mark, lv):
        return self.level[lv][self.ord[mark] >> (self.bits * (self.h - lv))]

    def above(self, a, b):
        return self.tin[a] <= self.tin[b] < self.tout[a]


class Hierarchy:
    """Preorder indexing of last nodes, with an ordered list of nonempty children."""

    def __init__(self, buckets, last):
        self.b = buckets
        self.last = list(last)
        self.root = buckets.root
        m = len(buckets.nodes)
        end = [[] for _ in range(m)]
        for v, a in enumerate(last):
            end[a].append(v)
        self.vertices = []
        start = [0] * (m + 1)
        for j, a in enumerate(buckets.pre):
            self.vertices.extend(end[a])
            start[j + 1] = len(self.vertices)
        self.rank = [0] * len(last)
        for j, x in enumerate(self.vertices):
            self.rank[x] = j
        self.span = [(start[buckets.tin[a]], start[buckets.tout[a]]) for a in range(m)]
        self.active = [a for a in buckets.pre if self.size(a)]
        self.children = {
            a: [b for b in buckets.nodes[a].children if self.size(b)] for a in self.active
        }

    def size(self, a):
        left, right = self.span[a]
        return right - left

    def members(self, a):
        left, right = self.span[a]
        return self.vertices[left:right]

    def has(self, a, x):
        left, right = self.span[a]
        return left <= self.rank[x] < right


def prefix(end, predicate):
    """Largest passing index in 1 through end. Return zero for an empty prefix."""
    lo, hi = 0, end + 1
    while hi - lo > 1:
        i = (lo + hi) // 2
        if predicate(i):
            lo = i
        else:
            hi = i
    return lo


def fixed(tree, k, bits=None):
    """Produce the marked-component splits in Section 5.

    A supplied bit width selects another arity for the finite examples.
    Instead of materializing the output level by level, this implementation
    computes the last interval of each vertex from its adjacent marks.
    """
    n = tree.n
    assert 2 <= k <= n
    L = ceil_log(n)
    d = min(k, 1 + isqrt(L - 1))
    if bits is None:
        bits = (L + d - 1) // d
    marks = tree.closure(tree.separators(k))
    t = Intervals(tree, marks, bits)
    last = [t.equal.get(x, -1) for x in range(n)]
    for x, records in tree.routes(marks):
        for mark, lo, hi in records:
            lv = prefix(t.h, lambda j: t.contains_path(t.mark_node(mark, j), lo, hi))
            a = t.mark_node(mark, lv)
            z = t.branch(a, x)
            if last[x] == -1 or t.nodes[z].depth > t.nodes[last[x]].depth:
                last[x] = z
    assert min(last) >= 0
    return Hierarchy(t, last), marks
