"""Finite checks for the two tours, the regular construction and the cycle orders."""
from collections import deque
from itertools import combinations, product
from random import Random

rng = Random(104729)


def neighbors(n, arcs):
    out = [[] for _ in range(n)]
    for u, v in arcs:
        out[u].append(v)
    return out


def distances(out, u, limit=None):
    d = {u: 0}
    queue = deque([u])
    while queue:
        x = queue.popleft()
        if limit is None or d[x] < limit:
            for y in out[x]:
                if y not in d:
                    d[y] = d[x] + 1
                    queue.append(y)
    return d


def weak(n, initial, remaining):
    closure = [distances(neighbors(n, remaining), x) for x in range(n)]
    return max(initial[u][v] for u in range(n) for v in closure[u] if u in closure[v])


def regular(n, arcs):
    assert len(arcs) == 2 * n and all((b, a) not in arcs for a, b in arcs)
    for ed in (arcs, {(b, a) for a, b in arcs}):
        out = neighbors(n, ed)
        assert all(len(xs) == 2 for xs in out)
        assert len(distances(out, 0)) == n


def pairings(indices):
    if not indices:
        yield ()
        return
    i = indices[0]
    for z in range(1, len(indices)):
        for tail in pairings(indices[1:z] + indices[z+1:]):
            yield ((i, indices[z]),) + tail


def cycle(word):
    return set(zip(word, word[1:] + word[:1]))


def check_tours():
    # Five base symbols, each occurring twice.
    n, m = 5, 10
    total = oriented = tests = 0
    for pairs in pairings(tuple(range(m))):
        total += 1
        v, s = [None] * m, [None] * m
        for x, (i, j) in enumerate(pairs):
            v[i] = v[j] = x
            s[i], s[j] = j, i
        base = cycle(v)
        if len(base) != m or any((j, i) in base for i, j in base):
            continue
        oriented += 1
        regular(n, base)
        red = cycle(list(range(2*m)))
        blue = cycle([x for i in range(m) for x in (2*i+1, 2*s[i])])
        arcs = red | blue
        regular(2*m, arcs)
        assert not red & blue
        assert all((u ^ z) & 1 for u, z in arcs)
        for u, z in arcs:
            a, b = v[u//2], v[z//2]
            assert a == b or (a, b) in base
        dis = [distances(neighbors(2*m, arcs), u) for u in range(2*m)]
        old = [distances(neighbors(n, base), u) for u in range(n)]
        edges = sorted(arcs)
        choices = [()] + [(e,) for e in edges]
        if oriented == 1:
            choices += list(combinations(edges, 2))
        for size in range(3, 40, 3):
            choices.append(rng.sample(edges, size))
        for cut in choices:
            bad = {v[u//2] for u, z in cut if v[u//2] == v[z//2]}
            killed = {(i,j) for i,j in base if i in bad}
            for i in range(m):
                if (2*i+1, (2*i+2) % (2*m)) in cut:
                    killed.add((v[i], v[(i+1) % m]))
            assert len(killed) <= 2 * len(cut)
            assert weak(n, old, base - killed) <= weak(2*m, dis, arcs - set(cut))
            tests += 1
    assert oriented and total == 945
    return total, oriented, tests


def factory():
    next_id = 0
    def allocate(k):
        nonlocal next_id
        start = next_id
        next_id += k
        return list(range(start, next_id))
    return allocate


def array(d, allocate):
    k = max(3, d)
    grid = [allocate(k) for _ in range(k)]
    ports = allocate(d)
    rows = [cycle(row) for row in grid]
    for i, port in enumerate(ports):
        p, q = grid[i][:2]
        rows[i].remove((p, q))
        rows[i].update(((p, port), (port, q)))
    arcs = set().union(*rows, *(cycle(list(col)) for col in zip(*grid)))
    return k, ports, rows, arcs


def good(arr, cut):
    k, ports, rows, arcs = arr
    if len(arcs & cut) >= k:
        return set()
    return {u for i, u in enumerate(ports) if not rows[i] & cut}


def check_arrays():
    cases = 0
    for d in range(1, 7):
        arr = array(d, factory())
        k, _, _, arcs = arr
        n = k*k + d
        choices = [()] + [(e,) for e in sorted(arcs)] + list(combinations(sorted(arcs),2))
        choices += [rng.sample(sorted(arcs), rng.randrange(3, 2*k)) for _ in range(20)]
        for cut in choices:
            alive = good(arr, set(cut))
            assert len(alive) >= d - len(cut)
            if alive:
                starts = min(alive)
                for ed in (arcs-set(cut), {(v,u) for u,v in arcs-set(cut)}):
                    assert alive <= set(distances(neighbors(n, ed), starts))
            cases += 1
    return cases


def channel(src, dst, b, allocate):
    e = set()
    current = src
    for _ in range(b):
        ids = allocate(5)
        e.update((ids[i], ids[(i+z) % 5]) for i in range(5) for z in (1,2)
                 if (i,z) != (0,1))
        if current == src:
            first = (current,ids[1])
        e.add((current, ids[1]))
        current = ids[0]
    e.add((current, dst))
    return e, first


def check_layers():
    # Small independent parameters test projection, not the asymptotic input size.
    families = [
        (2, [(0,1,1), (0,1,2), (1,0,1)]),
        (3, [(0,1,1), (1,2,2), (2,0,2), (0,1,1), (0,2,3)]),
        (4, [(0,1,2), (1,0,1), (1,3,1), (3,2,3), (2,1,2)])]
    instances = projected = distinct = 0
    for (n, internal), r, extra in product(families, (2,4,7,13), (0,5,8)):
        allocate = factory()
        arcs, designated, portlabel = set(), [], {}
        cout = [sum(u == v for u, _, _ in internal) for v in range(n)]
        cin = [sum(u == v for _, u, _ in internal) for v in range(n)]
        deficit_out = [v for v in range(n) for _ in range(cin[v]-cout[v])]
        deficit_in = [v for v in range(n) for _ in range(cout[v]-cin[v])]
        links = list(zip(deficit_out,deficit_in)) + [(v,(v+1)%n) for v in range(n)] + [(0,0)]
        d = [cout[v]+sum(i == v for i,_ in links) for v in range(n)]
        for cp in range(2):
            L = r + 1
            arrays = [[array(q, allocate) for q in d] for _ in range(L)]
            for k, layer in enumerate(arrays):
                for v, arr in enumerate(layer):
                    arcs.update(arr[-1])
                    for u in arr[1]:
                        portlabel[u] = (cp,k,v)
            outs = [[iter(a[1]) for a in layer] for layer in arrays]
            ins = [[iter(a[1]) for a in layer] for layer in arrays]
            for k in range(L):
                for u,v,b in internal:
                    e, _ = channel(next(outs[k][u]),next(ins[k][v]),b,allocate)
                    arcs.update(e)
                for idx,(u,v) in enumerate(links):
                    e, first = channel(next(outs[k][u]),next(ins[(k+1)%L][v]),1,allocate)
                    arcs.update(e)
                    if k == 0 and idx == len(links)-1:
                        designated.append(first)
        if extra:
            y = allocate(extra)
            arcs.update((u,y[(i+z)%extra]) for i,u in enumerate(y) for z in (1,2))
            designated.append((y[0],y[1]))
        for i, e in enumerate(designated):
            arcs.remove(e)
            arcs.add((e[0], designated[(i+1)%len(designated)][1]))
        N = max(max(e) for e in arcs)+1
        regular(N, arcs)
        out = neighbors(N,arcs)
        bd = [[0 if i == j else 100 for j in range(n)] for i in range(n)]
        for i,j,len_ in internal:
            bd[i][j] = min(bd[i][j], len_)
        for k,i,j in product(range(n),repeat=3):
            bd[i][j] = min(bd[i][j],bd[i][k]+bd[k][j])
        for src,(cp,k,u) in portlabel.items():
            for dst, length in distances(out,src,r).items():
                if dst in portlabel and portlabel[dst][1] == k:
                    c,_,v = portlabel[dst]
                    assert c == cp and bd[u][v] <= length
                    projected += 1
                    distinct += int(u != v)
        instances += 1
    assert distinct > 0
    return instances, projected, distinct


def check_orders():
    cases = marks = 0
    for n, alphabet in ((3,range(3)), (4,range(2))):
        for ab in product(alphabet,repeat=2*n):
            a,b = list(ab[:n]), list(ab[n:])
            if sum(a) > sum(b):
                a,b = b[::-1],a[::-1]
            A,B = sum(a),sum(b)
            loss = [[0]*n for _ in range(n)]
            for cut in range(n):
                for U in range(A):
                    order = [(cut+1+j)%n for j in range(n)]
                    ranks = [0]*n
                    j = start = 0
                    for u,v in zip(order,order[1:]):
                        j += int((U-start) % A < b[u])
                        ranks[v] = j
                        start += b[u]
                    for u,v in product(range(n),repeat=2):
                        if ranks[u] > ranks[v]:
                            loss[u][v] += a[cut]
                    marks += 1
            for u,v in product(range(n),repeat=2):
                steps = [(u+j)%n for j in range((v-u)%n)]
                p,q = sum(a[i] for i in steps),sum(b[i] for i in steps)
                d, rev = min(p,B-q),min(A-p,q)
                assert loss[u][v] <= A*d
                assert 2*(loss[u][v]+loss[v][u]) >= A*(d+rev)
            cases += 1
    return cases,marks


if __name__ == '__main__':
    print('pairings, valid base tours, deletion tests:',*check_tours())
    print('array damage tests:',check_arrays())
    print('layered examples, projected port pairs, distinct projections:',*check_layers())
    print('weighted cycles, break and shift cases:',*check_orders())
