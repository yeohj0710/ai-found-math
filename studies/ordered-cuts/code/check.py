"""Small deterministic checks for the ordered cut bounds. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement as multisets, product


def require(test):
    if not test:
        raise AssertionError("A finite check failed")


def directed_rounding():
    # Integer coordinates in units of 1/512. Test all short arcs, including ties.
    m, unit = 4, 512
    depth = m.bit_length()
    factor = 8 * depth.bit_length()
    grid = [0, 128, 129, 159, 160, 191, 192, 256, 320, 321, 352, 383, 384, 512]
    xs = [(0,) + t + (unit,) for t in multisets(grid, m - 1)]
    arcs = []
    for i, x in enumerate(xs):
        for j, y in enumerate(xs):
            if i == j:
                continue
            length = max(b - a for a, b in zip(x, y))
            if length < unit // 8:
                arcs.append((i, j, length, 1 + (i + 7 * j) % 11))
    out = {}

    def solve(lo, hi, current, edges):
        if not current:
            return
        require(lo <= hi)
        p = (lo + hi) // 2

        def midpoints(direction):
            thresholds = {64, 128}
            for i in current:
                t = xs[i][p - 1] - 256 if direction < 0 else 256 - xs[i][p]
                if 64 < t < 128:
                    thresholds.add(t)
            ts = sorted(thresholds)
            # Twice each midpoint avoids rounding.
            return [a + b for a, b in zip(ts, ts[1:])]

        for a, b in product(midpoints(-1), midpoints(1)):
            group = {}
            for i in current:
                x = xs[i]
                group[i] = -1 if 2 * x[p - 1] > unit + a else 1 if 2 * x[p] < unit - b else 0
            score = 0
            for v, w, length, cost in edges:
                stop_count = int(group[v] == 0) + int(group[w] == 0)
                score += cost * (unit * depth * (group[v] > group[w])
                                 - factor * length * (depth * stop_count + 2))
            if score <= 0:
                break
        else:
            raise AssertionError("No nonpositive local score")
        for i in current:
            if group[i] == 0:
                out[i] = p
        for g, left, right in [(-1, lo, p - 1), (1, p + 1, hi)]:
            solve(left, right, [i for i in current if group[i] == g],
                  [e for e in edges if group[e[0]] == group[e[1]] == g])

    solve(1, m, list(range(len(xs))), arcs)
    require(len(out) == len(xs))
    for i in range(1, m + 1):
        require(out[xs.index((0,) * i + (unit,) * (m + 1 - i))] == i)
    deletion = sum(c for i, j, _, c in arcs if out[i] > out[j])
    require(all(l or out[i] <= out[j] for i, j, l, _ in arcs))
    require(unit * deletion <= 4 * factor * sum(l * c for _, _, l, c in arcs))
    print(f"Directed rounding: {len(xs)} profiles, {len(arcs)} short arcs, cut cost {deletion}.")


def nested_intervals():
    # Small branching and scale ratio exercise identities (5)-(7), including tied indices.
    # Event (7) is checked before applying the deterministic implication that uses it.
    d, b, base = 3, 2, 8
    levels = b ** (2 * d)
    distances = [base ** (levels - j) for j in range(levels + 1)]
    trials = ties = events = stage_checks = early = 0
    for choices in product(range(b), repeat=2 * d):
        intervals = []
        left, size = 0, levels
        for choice in choices:
            size //= b
            left += choice * size
            intervals.append((left, left + size))
        starts = [l for l, _ in intervals]
        ties += int(len(set(starts)) < len(starts))
        for m in [distances[0] + 1, 3 * distances[0] // 2, 2 * distances[0]]:
            marks = [m - distances[i] for i in starts]
            for select in [min, max, lambda t: t[1], lambda t: sum(t) // d,
                           lambda t: min(t[-1], max(t[0], distances[0])),
                           lambda t: t[-1] if t[-1] >= 2 * distances[0] else t[0]]:
                trials += 1

                def outputs(values):
                    return [select(values[j:j + d]) for j in range(d + 1)]

                ys, ws = [], []
                for i in range(2 * d + 1):
                    y = outputs(marks[:i] + [m] * (2 * d - i))
                    w = [0] + [sum(4 * (m - v) >= 3 * dist for v in y)
                               for dist in distances[:-1]]
                    require(y == sorted(y) and w == sorted(w))
                    if ys:
                        require(all(u <= v for u, v in zip(y, ys[-1])))
                        require(all(u >= v for u, v in zip(y[1:], ys[-1])))
                        require(all(u - v in [0, 1] for u, v in zip(w, ws[-1])))
                    ys.append(y)
                    ws.append(w)
                final = starts[-1] + 1  # w[j+1] counts threshold j in zero-based arrays.
                require(max(ys[-1]) <= marks[-1])
                require(all(wj == d + 1 for wj in ws[-1][final:]))
                good = True
                for j in range(levels):
                    i = sum(s <= j for s in starts)
                    shifted = outputs([v + distances[j + 1] for v in marks])
                    require(all(f <= h <= g for f, h, g in zip(ys[-1], ys[i], shifted)))
                    good &= ws[-1][j + 1] == ws[i][j + 1]
                if good:
                    events += 1
                    w = ws[-1]
                    jumps = sum(x < y for x, y in zip(w, w[1:]))
                    require(w[starts[0]] == 0)
                    early += int(final < levels)
                    variation = 0
                    for i, ((l, r), stop) in enumerate(zip(intervals, starts[1:] + [final])):
                        old = ws[i]
                        require(l <= stop <= r)
                        require(w[l] >= old[l])
                        require(w[l + 1:stop + 1] == ws[i + 1][l + 1:stop + 1])
                        change = old[r] - old[l]
                        require(0 <= w[stop] - w[l] <= 1 + change)
                        variation += change
                        stage_checks += 1
                    require(d + 1 <= jumps + variation)
                    require(jumps <= len(set(ys[-1])))
    require(ties and 0 < early < events < trials and stage_checks == events * 2 * d)
    print(f"Nested intervals: {trials} tests, {ties} chains with ties, {events} stable tests.")
    print(f"Endpoints: {stage_checks} stage inequalities, {early} stable tests ending early.")


@lru_cache(None)
def height(m):
    return 0 if m <= 1 else 1 + height((m - 1).bit_length())


@lru_cache(None)
def coefficient(h):
    if h <= 1:
        return Q(1)
    return 2 * coefficient(h - 1) / (1 - Q(1, 4 * h * h)) + 32 * h * h


def supdiff(x, y):
    return max(abs(v - w) for v, w in zip(x, y))


@lru_cache(None)
def reduce_profile(x):
    m = len(x) - 1
    h = height(m)
    d = (m - 1).bit_length()
    require(height(d) == h - 1)
    a = Q(1, 16 * h * h)
    l, r = 1, m
    records, z = [], []
    for _ in range(d):
        p = (l + r) // 2
        left, right = x[l - 1], 1 - x[r]
        records.append((l, r, p, left, right))
        z.append(max(Q(0), min(Q(1), (max(left, right) - a) / (Q(1, 2) - 2 * a))))
        if l != r:
            if x[p] >= Q(1, 2):
                r = p
            else:
                l = p + 1
    require(l == r)
    return tuple(z + [Q(1)]), records, a


def recovery(x, j):
    """List the breakpoints and decision for one normalized draw in (0,1)."""
    m = len(x) - 1
    if m <= 2:
        return set(x), lambda u: next(i for i, p in enumerate(x) if p >= u)
    z, records, a = reduce_profile(x)
    l, r, p, left, right = records[j - 1]
    require(z[j - 1] < 1 and z[j] > 0)
    require(max(left, right) < Q(1, 2) - a)
    if l == r:
        return set(), lambda u: l
    if j == len(records):
        require(r == l + 1)
        return {x[p]}, lambda u: p if u < x[p] else p + 1
    return {left / a, right / a}, lambda u: l if left >= a * u else r if right >= a * u else p


@lru_cache(None)
def joint(x, y):
    m = len(x) - 1
    h = height(m)
    if m <= 2:
        sub = {(0, 0): Q(1)}
    else:
        zx, _, a = reduce_profile(x)
        zy, _, _ = reduce_profile(y)
        require(supdiff(zx, zy) <= supdiff(x, y) / (Q(1, 2) - 2 * a))
        sub = joint(zx, zy)
    answer = Counter()
    for (i, j), p in sub.items():
        tx, rx = recovery(x, i)
        ty, ry = recovery(y, j)
        breaks = sorted({Q(0), Q(1)} | {z for z in tx | ty if 0 < z < 1})
        for l, r in zip(breaks, breaks[1:]):
            u = (l + r) / 2
            s, t = rx(u), ry(u)
            require(1 <= s <= m and x[s] > 0 and x[s - 1] < 1)
            require(1 <= t <= m and y[t] > 0 and y[t - 1] < 1)
            answer[s, t] += p * (r - l)
    require(sum(answer.values()) == 1)
    mismatch = sum(p for (i, j), p in answer.items() if i != j)
    require(mismatch <= coefficient(h) * supdiff(x, y))
    return answer


def undirected_rounding():
    count = 0
    for m in [1, 2, 3, 4, 5, 16, 17]:
        profiles = set()
        for i in range(1, m + 1):
            profiles.add((Q(0),) * i + (Q(1),) * (m + 1 - i))
        for l, r in [(1, m), (1, (m + 1) // 2), (m // 2 + 1, m)]:
            for p in [1, 15, 16, 17, 127, 2047, 2048, 2049, 4081]:
                profiles.add((Q(0),) * l + (Q(p, 4096),) * (r - l) + (Q(1),) * (m + 1 - r))
        for x, y in multisets(sorted(profiles), 2):
            joint(x, y)
            count += 1
    print(f"Undirected rounding: {count} joint laws checked exactly, up to 17 labels.")


def prefix_test():
    # One full level on the alphabet [5] starting from the two distinct singletons.
    # All 3^2 digit pairs have equal mass. Each edge has scaled cost one.
    b = 5
    edges = []
    for a, c in product(range(2, b), repeat=2):
        u = ((a, 1), (a, b))
        v = ((a, c), (a, c))
        for p in sorted(set(u + v)):
            require(abs(sum(x <= p for x in u) - sum(x <= p for x in v)) <= 1)
        edges.append((u, v))
    vertices = sorted({x for e in edges for x in e})
    endpoints = sorted((v[t], t, v) for v in vertices for t in [0, 1])
    demands = set()
    for i, (a, t, x) in enumerate(endpoints):
        for j, (c, s, y) in enumerate(endpoints):
            if t == 0 and s == 1:
                require((i >= j) == (a > c))
                if i >= j:
                    demands.add((x, y))
    require(all((v, w) not in demands and (w, v) not in demands for v, w in edges))
    best = len(edges)
    for mask in range(1 << len(edges)):
        groups = {x: {x} for x in vertices}
        for i, (x, y) in enumerate(edges):
            if not (mask >> i & 1):
                u = groups[x] | groups[y]
                for v in u:
                    groups[v] = u
        if all(y not in groups[x] for x, y in demands):
            for v in vertices:
                require(max(x[0] for x in groups[v]) <= min(x[1] for x in groups[v]))
            best = min(best, mask.bit_count())
    require(best == 6)
    print(f"Prefix construction: {1 << len(edges)} edge subsets, minimum deletion {best}/9.")


def layered_graph():
    # Sources 0 and 1, sinks 2 and 3, intermediate vertex 4.
    arcs = [(0, 4, 2), (1, 4, 1), (4, 2, 2), (4, 3, 2),
            (1, 3, 1), (0, 3, 3), (3, 4, 1), (4, 0, 1)]
    n, k, layers = 5, 2, 20
    demands = [(0, 2), (1, 2), (1, 3)]
    static_opt = sum(c for _, _, c in arcs)
    for mask in range(1 << len(arcs)):
        reach = [{i} for i in range(n)]
        for _ in range(n):
            for j, (v, w, _) in enumerate(arcs):
                if not (mask >> j & 1):
                    reach[w].update(reach[v])
        if all(s not in reach[t] for s, t in demands):
            static_opt = min(static_opt, sum(c for j, (_, _, c) in enumerate(arcs) if mask >> j & 1))
    # Represent a reachable set by bits. Safe overestimates also certify a cut.
    states = [s for s in product(range(1 << k), repeat=n)
              if all(s[i] >> i & 1 for i in range(k))
              and all(not (s[j] >> i & 1) for i, j in demands)]
    moves = {x: [] for x in states}
    for x, y in product(states, repeat=2):
        if any(a & ~b for a, b in zip(x, y)):
            continue
        cost = sum(c for v, w, c in arcs if x[v] & ~y[w])
        if x == y:
            require(cost >= static_opt)
        moves[x].append((y, cost))
    dp = {x: 0 for x in states}
    for _ in range(layers):
        dp = {x: min(dp[y] + c for y, c in moves[x]) for x in states}
    optimum = min(dp.values())
    require((layers - n * k) * static_opt <= optimum <= layers * static_opt)
    print(f"Layering: static cut {static_opt}, layered cut {optimum} on {layers} transitions.")


def time_test():
    # Delays straddling two- and three-step routes in a unit network.
    arcs = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]
    result = []
    for delay in range(1, 6):
        for r in range(1, 5):
            # Latest source time reaching a vertex. Time zero means no source.
            costs = {(1, 0, 0, 0): 0}
            for w in range(2, r + delay + 1):
                nxt = {}
                for x, c in costs.items():
                    for i, j in product(range(x[1], r + 1), range(x[2], r + 1)):
                        y = (min(w, r), i, j, max(0, w - delay - 1))
                        z = c + sum(x[a] > y[b] for a, b in arcs)
                        if y not in nxt or z < nxt[y]:
                            nxt[y] = z
                costs = nxt
            cut = min(costs.values())
            # With delay at least two, departures at 1,...,r+D-2 all fit.
            # At departure w use source time min(w,r), waiting at s if needed.
            require(cut == (0 if delay < 2 else 2 * (r + delay - 2)))
            result.append(cut)
    # In a good block the three terminal labels below must remain fixed.
    n, k = 4, 3
    q = 4 * n * k
    step = 8 * q
    offset = (k + 1) * step
    for i, w, error in product(range(1, k + 1), range(q), range(step // 2)):
        value = w - (offset - i * step) + error
        require((value + offset) // step == i)
    # Every nondecreasing trace on the single remaining core vertex.
    traces = 0
    for labels in multisets(range(1, k + 1), q):
        require(sum(a == b for a, b in zip(labels, labels[2:])) >= q // 2)
        traces += 1
    print(f"Time expansion: {len(result)} finite cuts, {traces} traces on a {q}-time block.")


if __name__ == "__main__":
    directed_rounding()
    nested_intervals()
    undirected_rounding()
    prefix_test()
    layered_graph()
    time_test()
