"""Reference construction for Theorem 2 in the companion paper. Python 3.10+.

Call approximate(n, edges), with edges of the form (u,v) or (u,v,weight).
Weights must be nonnegative integers. New pairs are allowed. Small inputs
usually stop before the first replacement because the proven cutoff is high.

The toy parameter is for structural tests only. It lowers the degree cutoff
and fixes the bin count. A piece without a certified coloring is kept intact.
In this mode there is no asymptotic output size claim.
"""
from collections import Counter, defaultdict, deque
from math import comb, isqrt
import json
import sys


def ordered(x, y):
    return (x, y) if x < y else (y, x)


def grid_edges(n):
    """Four forward arcs per vertex, counted as undirected edges with copies."""
    q = isqrt(n)
    assert q*q == n
    for i in range(n):
        x, y = divmod(i, q)
        for bump in (0, 1):
            yield i, ((x+2*y+bump) % q)*q+y
            yield i, x*q+(y+2*x+bump) % q


def edge_halves(edges):
    """Halve a directed edge set in the outgoing and incoming copies."""
    adj = defaultdict(list)
    pairs = list(edges)

    def attach(x, y, j):
        adj[0, x].append(((1, y), j))
        adj[1, y].append(((0, x), j))

    for j, (x, y) in enumerate(pairs):
        attach(x, y, j)
    serial = len(pairs)
    for side, v in list(adj):
        if len(adj[side, v]) % 2:
            attach(-1 if side else v, v if side else -1, serial)
            serial += 1
    if len(adj[0, -1]) % 2:
        attach(-1, -1, serial)
        serial += 1
    assert all(len(a) % 2 == 0 for a in adj.values())
    used = [False]*serial
    halves = [[], []]
    for start in adj:
        v = start
        parity = 0
        while adj[v]:
            w, j = adj[v].pop()
            if not used[j]:
                used[j] = True
                if j < len(pairs):
                    halves[parity].append(pairs[j])
                parity = 1-parity
                v = w
        assert v == start and parity == 0
    assert all(used)
    return halves


def edge_coloring(edges, b):
    pairs = {0: sorted(edges)}
    for _ in range(b.bit_length()-1):
        pairs = {2*c+j: child for c, part in pairs.items()
                 for j, child in enumerate(edge_halves(part)) if child}
    return {e: color for color, group in pairs.items() for e in group}


def moments(s, ell):
    # moments[r][j] = E[(sum of r signs) ** (2*j)].
    table = [[1]+[0]*ell]
    for _ in range(s):
        prev = table[-1]
        table.append([sum(comb(2*j, 2*k)*prev[k] for k in range(j+1))
                      for j in range(ell+1)])
    return table


def signed_half(vertices, tests, ell, table):
    incident = defaultdict(list)
    for i, test in enumerate(tests):
        for v in test:
            incident[v].append(i)
    left = list(map(len, tests))
    level = [0]*len(tests)
    norm = [(len(vertices).bit_length()-a.bit_length())*2*ell for a in left]
    binom = [comb(2*ell, 2*j) for j in range(ell+1)]

    def score(i, value):
        suffix = table[left[i]-1]
        return sum(binom[j]*value**(2*(ell-j))*suffix[j]
                   for j in range(ell+1)) << norm[i]

    result = {}
    for v in vertices:
        diff = sum(score(i, level[i]+1)-score(i, level[i]-1) for i in incident[v])
        sign = 1 if diff <= 0 else -1
        result[v] = int(sign > 0)
        for i in incident[v]:
            level[i] += sign
            left[i] -= 1
    return result


def color_vertices(vertices, tests, b, ell, toy):
    """One color per vertex, shared across all the bit layers."""
    allsets = tests+[vertices]
    table = moments(len(vertices), ell)
    labels = {v: 0 for v in vertices}
    for _ in range(b.bit_length()-1):
        parts = defaultdict(list)
        for v in vertices:
            parts[labels[v]].append(v)
        by_part = defaultdict(list)
        for group in allsets:
            split = defaultdict(list)
            for u in group:
                split[labels[u]].append(u)
            for c, target in split.items():
                by_part[c].append(target)
        new = {}
        for c, elems in parts.items():
            bits = signed_half(elems, by_part[c], ell, table)
            new.update({v: 2*c+bits[v] for v in elems})
        labels = new

    def valid(col):
        for T in allsets:
            sizes = Counter(col[v] for v in T)
            if len(sizes) != b or any(2*b*r < len(T) or b*r > 2*len(T)
                                      for r in sizes.values()):
                return False
        return True

    if valid(labels):
        return labels
    if not toy:
        raise AssertionError("proven coloring parameters failed")
    cyclic = {v: i % b for i, v in enumerate(vertices)}
    return cyclic if valid(cyclic) else None


def peel(vertices, edges, D):
    neighbors = {v: set() for v in vertices}
    for x, y in edges:
        neighbors[x].add(y)
        neighbors[y].add(x)
    queue = deque(v for v in vertices if len(neighbors[v]) < D)
    removed = set()
    while queue:
        x = queue.popleft()
        for y in sorted(neighbors[x]):
            neighbors[y].remove(x)
            removed.add(ordered(x, y))
            if len(neighbors[y]) == D-1:
                queue.append(y)
        neighbors[x].clear()
    return edges-removed, {v: sorted(T) for v, T in neighbors.items() if T}, removed


def replace_layer(edges, neighbors, labels, b, stats):
    """One simple layer and one common bin map. Return its replacement."""
    colors = edge_coloring(edges, b)
    assigned = {}
    H = Counter()
    for u, row in neighbors.items():
        cells = [[] for _ in range(b)]
        for v in row:
            cells[labels[v]].append(v)
        used = Counter()
        for v in row:
            c = colors[ordered(u, v)]
            assigned[u, v] = cells[c][used[c] % len(cells[c])]
            used[c] += 1
        assert max(used.values())*b <= len(row)+2*b
        assert all(used[c] <= 4*len(cells[c]) for c in range(b))
        t = 1
        while t < max(map(len, cells)):
            t *= 4
        assert b*t <= 8*len(row)
        table = [[L[j % len(L)] for j in range(t)] for L in cells]
        assert max(Counter(x for L in table for x in L).values()) <= 16
        for i, j in grid_edges(b):
            for x, y in zip(table[i], table[j]):
                if x != y:
                    H[ordered(x, y)] += 1
        for i, j in grid_edges(t):
            for L in table:
                if L[i] != L[j]:
                    H[ordered(L[i], L[j])] += 1
        stats['tables'] += 1
    for u, v in sorted(edges):
        x, y = assigned[u, v], assigned[v, u]
        assert labels[x] == labels[y]
        if x != y:
            H[ordered(x, y)] += 1
            stats['connectors'] += 1
        else:
            stats['loop_connectors'] += 1
    assert sum(H.values()) <= 129*len(edges)
    return H


def approximate(n, edges, depth=None, *, toy=None, check=None):
    """Return {(u,v): weight}, accounting counters and actual depth limit.

    Optional check(original, candidate, depth_used) runs at each nonempty
    replacement layer and once after the whole construction.
    """
    if type(n) is not int or n < 1:
        raise ValueError("positive vertex count required")
    E = Counter()
    z = 0
    for record in edges:
        if len(record) not in (2, 3):
            raise ValueError("expected (u, v) or (u, v, weight)")
        x, y = record[:2]
        w = record[2] if len(record) == 3 else 1
        if any(type(a) is not int for a in (x, y, w)) or not 0 <= x < n or not 0 <= y < n or w < 0:
            raise ValueError("invalid vertex or weight")
        z += 1
        if x != y and w:
            E[ordered(x, y)] += w
    ell = max(2, n.bit_length(), z.bit_length(), sum(E.values()).bit_length())
    cap = (ell-1).bit_length()
    if depth is None:
        depth = isqrt(cap-1)+1
    if type(depth) is not int or depth < 1 or (not toy and depth > cap):
        raise ValueError("depth out of range")
    b = 4
    while (b//4)**depth < n:
        b *= 4
    D = b * (1 << ((2**14*ell**3)-1).bit_length())
    if toy:
        b, D = toy
        if b < 4 or b & (b-1) or b.bit_length() % 2 != 1 or D < 2*b:
            raise ValueError("toy mode requires a power of four and D >= 2*b")
    output = Counter()
    stats = Counter()
    max_bits = ell+1+8*depth

    def rec(V, graph, level):
        stats['calls'] += 1
        stats['active_vertices'] += len(V)
        stats['deepest_call'] = max(stats['deepest_call'], level)
        if len(V) <= D or not graph or level == depth:
            if not toy and level == depth:
                assert len(V) <= 1
            output.update(graph)
            return
        bits = defaultdict(set)
        for e, w in graph.items():
            assert w.bit_length() <= ell+1+8*level
            while w:
                value = w & -w
                bits[value].add(e)
                w -= value
        assert len(bits) <= max_bits
        cores, tests = [], []
        for value, pairs in sorted(bits.items()):
            core, neighbors, removed = peel(V, pairs, D)
            assert len(removed) <= D*len(V)
            for e in removed:
                output[e] += value
            stats['peeled_bit_records'] += len(removed)
            if core:
                cores.append((value, core, neighbors))
                tests.extend(neighbors.values())
        if not cores:
            return
        labels = color_vertices(V, tests, b, min(ell, 4) if toy else ell, toy)
        if labels is None:
            stats['toy_fallbacks'] += 1
            for value, core, _ in cores:
                for e in core:
                    output[e] += value
            return
        groups = defaultdict(Counter)
        names = defaultdict(list)
        for v in V:
            names[labels[v]].append(v)
        valid_pairs = {ordered(c, z) for c, z in grid_edges(b)}
        for value, core, neighbors in cores:
            H = replace_layer(core, neighbors, labels, b, stats)
            if check:
                check(Counter(core), H, 1)
            stats['replaced_layers'] += 1
            for (x, y), cnt in H.items():
                key = ordered(labels[x], labels[y])
                assert key[0] == key[1] or key in valid_pairs
                groups[key][x, y] += cnt*value
        prev = sum(len(core) for _, core, _ in cores)
        later = sum(x.bit_count() for g in groups.values() for x in g.values())
        assert later <= 129*prev
        occurrences = Counter()
        for (i, j), child in sorted(groups.items()):
            current = sorted(names[i]+(names[j] if i != j else []))
            occurrences.update(current)
            assert len(current)*b <= 4*len(V)
            if not toy:
                assert len(current)**depth*n <= len(V)**depth
            rec(current, child, level+1)
        assert max(occurrences.values(), default=0) <= 9

    rec(list(range(n)), E, 0)
    assert sum(output.values()) <= 129**depth*sum(E.values())
    assert stats['active_vertices'] <= n*sum(9**i for i in range(depth+1))
    if not toy:
        assert len(output) <= D * max_bits * stats['active_vertices']
    if check:
        check(E, output, depth)
    return output, dict(stats), depth


if __name__ == "__main__":
    spec = {"n": 12, "edges": [[x, y] for x in range(12) for y in range(x+1, 12)]}
    if len(sys.argv) > 1:
        with open(sys.argv[1], encoding="utf-8-sig") as f:
            spec = json.load(f)
    out, counters, h = approximate(spec["n"], spec["edges"], spec.get("depth"))
    print(json.dumps({"n": spec["n"], "depth": h, "counts": counters,
                      "edges": [[u, v, w] for (u, v), w in sorted(out.items())]}))
