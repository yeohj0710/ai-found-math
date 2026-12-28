"""Fixed test runs for the rules of the paper. Small forced parameters, no measurement of running time."""
import random
import bucket_queue
import forest
import forest_cut
import simulate as S

graphs = full = partial = checks = 0
for seed in range(1500):
    r = random.Random(seed)
    n = r.randint(2, r.choice((8, 20, 60, 150)))
    w, e = S.gen(r, n, r.randint(0, n // 2), r.choice((0, 1, 3, 20, 1000)), r.choice((0, .3, .8)))
    marked = {x for x in e if r.random() < r.choice((0, 0, .1, .3))}
    g, k, b = r.choice((2, 3, 4)), r.choice((2, 3, 5)), r.choice((1, 2, 3))
    sim = S.Sim(n, w, marked, r.randrange(n), rnd=r, g=g, k=k, b=b, F=r.choice((2, 3, 4)),
                I0=r.choice((1, 2, 4, 16)), S0=r.choice((1, 2, 4, 8)), lim=r.choice((3, 3, 6)))
    st = sim.run()  # compares every distance with Dijkstra and stops on a difference
    for name, (x, y) in S.ineq(sim.c, n, len(e), g, k, b).items():
        assert x <= y, (name, x, y, seed)
        checks += 1
    graphs += 1
    full += st['full']
    partial += st['partial']
print(graphs, 'digraphs: distances equal to Dijkstra,', checks, 'counts within their bounds;', full, 'full and', partial, 'partial returns')
for mod, m in ((forest, 1500), (forest_cut, 60)):
    for seed in range(m):
        mod.Sim(seed).run()
    print(m, 'random runs of', mod.__name__, 'with deaths in arbitrary order: restoration and counts right')
st = {}
for seed in range(60):
    bucket_queue.run(seed, st)
print('60 runs of the queue:', st['moved'], 'whole buckets moved, every pull right')
print('OK')
