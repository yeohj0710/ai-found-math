"""Small deterministic examples from the proofs. Standard library only."""
from collections import deque
from itertools import combinations, product
from bisect import bisect_right


def check(condition):
    if not condition:
        raise AssertionError("Check failed")


def window_tests():
    d, b, base = 2, 3, 8
    levels = b ** (2 * d)
    dist = [base ** (levels - j) for j in range(levels + 1)]
    k = dist[0]
    all_marks = [k + 1, k + 2, k + k // 4, k + k // 2, 2 * k - 1, 2 * k]
    chains = []
    for choices in product(range(b), repeat=2 * d):
        left, width = 0, levels
        chain = []
        for choice in choices:
            width //= b
            left += choice * width
            chain.append((left, left + width))
        chains.append(chain)
    total = stable = early = stage = outside = 0
    for subset in [None, all_marks, all_marks[::2], all_marks[1::2], all_marks[-1:]]:
        full = subset is None
        if full:
            subset = all_marks
        options = [1] + subset
        for select in (min, max, lambda t: sum(t) // d, lambda t: max(t) if max(t) == 2 * k else min(t)):
            def outputs(marks):
                if full:
                    return [select(marks[z:z+d]) for z in range(d + 1)]
                return [options[bisect_right(options, select(marks[z:z+d])) - 1]
                        for z in range(d + 1)]

            for m in all_marks:
                # Both retained and omitted source indices enter the translation test.
                variation = [0] * (2 * d)
                for chain in chains:
                    starts = [l for l, _ in chain]
                    marks = [m - dist[j] for j in starts]
                    total += 1
                    outside += int(m not in subset)
                    ys, ws = [], []
                    for i in range(2 * d + 1):
                        y = outputs(marks[:i] + [m] * (2 * d - i))
                        w = [0] + [sum(4 * (m - v) >= 3 * delta for v in y) for delta in dist[:-1]]
                        check(y == sorted(y) and w == sorted(w))
                        if i:
                            check(all(u <= v for u, v in zip(y, ys[-1])))
                            check(all(u >= v for u, v in zip(y[1:], ys[-1])))
                            check(all(u - v in (0, 1) for u, v in zip(w, ws[-1])))
                        ys.append(y)
                        ws.append(w)
                    good = True
                    for j in range(levels):
                        i = bisect_right(starts, j)
                        shift = dist[j + 1]
                        high = ([2 * k] * (d + 1) if m + shift > 2 * k
                                else outputs([v + shift for v in marks]))
                        check(all(f <= h <= g for f, h, g in zip(ys[-1], ys[i], high)))
                        good &= ws[-1][j + 1] == ws[i][j + 1]
                    if m not in subset:
                        continue
                    check(not any(ws[0]))
                    changes = [ws[i][r] - ws[i][l] for i, (l, r) in enumerate(chain)]
                    for i, delta in enumerate(changes):
                        variation[i] += delta
                    if good:
                        stable += 1
                        last = starts[-1] + 1
                        early += int(last < levels)
                        w = ws[-1]
                        check(w[starts[0]] == 0 and min(w[last:]) == d + 1)
                        jumps = 0
                        for i, ((l, r), stop) in enumerate(zip(chain, starts[1:] + [last])):
                            check(l <= stop <= r)
                            check(w[l] >= ws[i][l])
                            check(w[l + 1:stop + 1] == ws[i + 1][l + 1:stop + 1])
                            check(0 <= w[stop] - w[l] <= 1 + changes[i])
                            jumps += int(w[stop] > w[l])
                            stage += 1
                        check(d + 1 <= jumps + sum(changes))
                        check(jumps <= len(set(ys[-1])))
                if m in subset:
                    check(variation[0] == 0)
                    for u, v in zip(variation, variation[1:]):
                        check(b * v <= u + len(chains))
                    check(all((b - 1) * v <= len(chains) for v in variation))
    check(0 < early < stable < total - outside and stage == 2 * d * stable)
    print(f"Translation: {total} trials, {outside} outside the chosen subset.")
    print(f"Retained: {stable} stable, {early} ending early, {stage} interval inequalities.")

def has_cycle(graph, vertices):
    # Remove sinks first.
    degree = {v: 0 for v in vertices}
    pred = {v: [] for v in vertices}
    for u in vertices:
        for v in graph[u]:
            if v in vertices:
                degree[u] += 1
                pred[v].append(u)
    stack = [v for v in vertices if not degree[v]]
    count = 0
    while stack:
        v = stack.pop()
        count += 1
        for u in pred[v]:
            degree[u] -= 1
            if not degree[u]:
                stack.append(u)
    return count < len(vertices)


def distances(graph, source, allowed):
    distance = {source: 0}
    todo = deque([source])
    while todo:
        u = todo.popleft()
        for v in graph[u]:
            if v in allowed and v not in distance:
                todo.append(v)
                distance[v] = distance[u] + 1
    return distance


def ring(g, width):
    graph = [[] for _ in range(g * (1 + width))]
    cycle = set(range(g))
    for i in cycle:
        graph[i].append((i + 1) % g)
    previous = cycle
    for j in range(g):
        layer = list(range(g + j * width, g + (j + 1) * width))
        for u in previous:
            graph[u].extend(layer)
        previous = layer
    for u in previous:
        graph[u].extend(sorted(cycle))
    return graph, cycle


def toy():
    # An elementary base graph, with two private returns per portal.
    graph, cycle = ring(3, 1)
    for v in cycle:
        for _ in range(2):
            path = [v]
            for _ in range(3):
                path.append(len(graph))
                graph.append([])
            for u, w in zip(path, path[1:] + [v]):
                graph[u].append(w)
    vertices = set(range(len(graph)))
    on_shortest = set()
    for v in vertices:
        dist = distances(graph, v, vertices)
        check(len(dist) == len(vertices))
        length = 1 + min(dist[u] for u in vertices if v in graph[u])
        check(length >= 3)
        if length == 3:
            on_shortest.add(v)
    check(on_shortest == cycle)
    counts, acyclic_counts, tested = [], [], 0
    for size in range(6):
        count = acyclic = 0
        for seq in combinations(sorted(vertices), size):
            s = set(seq)
            tested += 1
            if has_cycle(graph, vertices - s):
                continue
            count += 1
            if size == 3:
                check(s == cycle)
            if not has_cycle(graph, s):
                acyclic += 1
        counts.append(count)
        acyclic_counts.append(acyclic)
    check(counts[:4] == [0, 0, 0, 1])
    check(acyclic_counts == [0, 0, 0, 0, 0, 81])
    print(f"Toy: {tested} subsets, unique minimum of size 3, 81 acyclic minima of size 5.")

def exchange():
    g = 1024
    graph, s = ring(g, 3)
    n = len(graph)
    check(256 * n <= g * g and 8 * len(s) <= 9 * g)
    vertices = set(range(n))
    a = vertices - s
    check(not has_cycle(graph, a))
    f = distances(graph, 0, vertices)
    levels = [[] for _ in range(g)]
    for v in vertices:
        if f[v] < g:
            levels[f[v]].append(v)
    total = 0
    for t in range((g + 2) // 3, 2 * g // 3 + 1):
        y = set(levels[t])
        check(len(y & s) == 1 and g * len(y) <= 8 * n)
        p, = y & s
        b = a | {p}
        d = distances(graph, p, b)
        inner = [[] for _ in range(g)]
        for v in a:
            if v in d and d[v] < g:
                inner[d[v]].append(v)
        options = [i for i in range(1, g) if y.isdisjoint(inner[i]) and g * len(inner[i]) <= 4 * n]
        check(options)
        # Verify one choice for every possible first level.
        x = set(inner[options[len(options) // 2]])
        red = (s - {p}) | x
        check(not has_cycle(graph, red) and not has_cycle(graph, vertices - red))
        check(red.isdisjoint(y) and g * (len(red) - len(s)) <= 4 * n)
        total += 1
    print(f"Exchange: {total} first levels on {n} vertices, both parts acyclic.")


if __name__ == "__main__":
    window_tests()
    toy()
    exchange()
