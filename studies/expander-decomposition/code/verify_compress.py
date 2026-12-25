"""Check the three-edge replacement, spectral bounds and induced transfer.

Toy bins and degree cutoffs expose the construction at small sizes.
The PSD comparisons below use exact integer arithmetic. The tiny partition
oracle enumerates cuts, as does the reference trimming routine.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
import random
from compress import approximate, edge_coloring, grid_edges, ordered
import verify_pipeline as tests

counts = Counter()
rng = random.Random(442051)


def psd(A):
    """Symmetric fraction-free elimination, allowing a zero row."""
    n = len(A)
    div = 1
    for i in range(n):
        pivot = A[i][i]
        assert pivot >= 0
        if not pivot:
            assert not any(A[i][i+1:])
            continue
        for j in range(i+1, n):
            for k in range(j, n):
                a = A[j][k]*pivot-A[i][k]*A[i][j]
                A[j][k], r = divmod(a, div)
                assert r == 0
        div = pivot
    counts['exact_psd_tests'] += 1


def difference(n, lhs, a, rhs, b):
    mat = [[0]*n for _ in range(n)]
    for edges, c in [(lhs, a), (rhs, -b)]:
        for (i, j), w in edges.items():
            i, j = ordered(i, j)
            mat[i][i] += c*w
            mat[j][j] += c*w
            mat[i][j] -= c*w
            mat[j][i] -= c*w
    return mat


def check(F, H, h):
    ids = {v: i for i, v in enumerate(sorted(set(tests.degrees(F)) | set(tests.degrees(H))))}
    n = len(ids)
    G = {(ids[u], ids[v]): w for (u, v), w in F.items()}
    A = {(ids[u], ids[v]): w for (u, v), w in H.items()}
    assert all(x != y and w > 0 for (x, y), w in A.items())
    if G == A:
        counts['unchanged_graphs'] += 1
        return
    if n <= 50:
        psd(difference(n, G, 1087**h, A, 1))
        psd(difference(n, A, 60**h, G, 1))
    else:
        # Limit the cost of dense integer elimination on the larger examples.
        for _ in range(60):
            x = [rng.randint(-300, 300) for _ in range(n)]
            def energy(B):
                return sum(w*(x[u]-x[v])**2 for (u, v), w in B.items())
            f, a = energy(G), energy(A)
            assert f <= 60**h*a and a <= 1087**h*f
            counts['larger_vector_tests'] += 1
    if n <= 12:
        for mask in range(1, 1 << (n-1)):
            S = {i for i in range(n) if mask & (1 << i)}
            f, a = tests.cut(G, S), tests.cut(A, S)
            assert f <= 60**h*a and a <= 1087**h*f
            counts['nontrivial_cut_tests'] += 1
    counts['changed_graphs'] += 1


def partitioner(Y, H, w, eta):
    vertices = sorted(Y)
    ids = {x: i for i, x in enumerate(vertices)}
    edges = [(ids[x], ids[y], value) for (x, y), value in H.items()]
    A, info, h = approximate(len(Y), edges, 1, toy=(4, 8), check=check)
    A = Counter({(vertices[x], vertices[y]): c for (x, y), c in A.items()})
    counts['transfer_layers'] += info.get('replaced_layers', 0)
    # A safe factor valid for all masks, regardless of measured slack.
    R = 2048**h
    u = {v: R*w[v] for v in Y}
    assert all(tests.degrees(A)[v] <= u[v] for v in Y)
    vectors = [{x: a, y: a} for (x, y), a in A.items()]
    parts = tests.oracle(Y, u, eta/(R*R), vectors)
    K = tests.validate(Y, A, u, parts, eta/(R*R), 'small')
    assert tests.crossing(H, parts) <= eta*tests.mass(w, Y)
    for S in tests.sets(Y):
        assert tests.loss(w, parts, S) <= K*tests.cut(H, S)
        counts['transfer_inequalities'] += 1
    return parts


def edge_tests():
    n = 5
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        E = {p for i, p in enumerate(pairs) if mask >> i & 1}
        d = tests.degrees(Counter(E))
        for b in (2, 4, 8):
            colors = edge_coloring(E, b)
            assert set(colors) == E and all(0 <= c < b for c in colors.values())
            incidence = Counter((v, c) for e, c in colors.items() for v in e)
            assert all(b*size <= d[v]+2*b for (v, _), size in incidence.items())
            counts['edge_colorings'] += 1
    for n in [4, 16, 64]:
        grid = Counter(ordered(x, y) for x, y in grid_edges(n))
        full = Counter(combinations(range(n), 2))
        assert list(tests.degrees(grid).values()) == [8]*n
        psd(difference(n, grid, 2*n, full, 1))
        counts['grid_gaps'] += 1


def main():
    edge_tests()
    for n in (1, 3, 12, 22):
        edges = [(x, y, 1 << ((x+y) % 3)) for x, y in combinations(range(n), 2)]
        A, _, _ = approximate(n, edges+[(0, 0, 3)])
        assert A == {(x, y): w for x, y, w in edges}
        counts['full_parameter_stops'] += 1
    for n in (9, 12, 16, 20, 24, 32, 36, 48, 64, 72, 128):
        for mode in range(4 if n <= 36 else 1):
            pairs = list(combinations(range(n), 2))
            if mode == 0:
                edges = pairs
            elif mode == 1:
                edges = [(i, j, 5) for i, j in pairs]+[(j, i, 6) for i, j in pairs]
            elif mode == 2:
                edges = [(i, j, 1+rng.randint(0, 1)*5) for i, j in pairs if rng.random() > 0.1]
            else:
                edges = [(i, j, 3) for i, j in pairs if i < n//2 <= j]
            A, info, _ = approximate(n, edges, 2, toy=(4, 8), check=check)
            counts.update({k: v for k, v in info.items() if k != 'deepest_call'})
            counts['two_level_inputs'] += int(info['deepest_call'] > 1)
            counts['graph_inputs'] += 1
            if mode == 3 and n >= 16 and info.get('replaced_layers'):
                S = set(range(n//2))
                assert tests.cut(A, S) > 0
                counts['bipartition_recoveries'] += 1
            if n == 128:
                counts['example_input_edges'] = len(edges)
                counts['example_output_pairs'] = len(A)
    for n, scale, extra in [(9, 1, 0), (9, 7, 0), (9, 2**57, 1),
                            (9, 2**55, 2), (9, 2**55, 3), (12, 1, 0)]:
        G = Counter({e: scale for e in combinations(range(n), 2)})
        if extra:
            G[n, n] = 2**58 if extra == 2 else 1
            if extra != 3:
                G[0, n] = 1
        P = tests.pipeline(G, Fraction(1, 4), partitioner)
        # One small loop and one link give relative boundary 1/3.
        assert len(P) == (2 if extra in (2, 3) else 1)
    for key in ('two_level_inputs', 'bipartition_recoveries', 'transfer_layers',
                'exact_psd_tests', 'connectors', 'loop_connectors'):
        assert counts[key] > 0
    print(json.dumps({'seed': 442051, 'counts': counts, 'transfer': tests.stats,
                      'scope': 'Toy thresholds, exact PSD up to order 50 and on the grids, '
                               'larger vector tests, exhaustive partition and trim oracles.'},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
