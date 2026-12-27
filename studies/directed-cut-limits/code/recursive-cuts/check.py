"""Finite checks for recursive directed cuts. Python 3.10+ with the standard library."""
from collections import Counter
from itertools import permutations, product
from math import log
from fractions import Fraction


def denominators(p):
    q = min(p, 1.0 - p)
    if q <= 0:
        return (0.0,) * 6
    t = -log(q)
    return (q, p*(1-p), q*(1+t)**0.5, q*(1+t), q*t, q*t - (1-q)*log(1-q))


def cuts_and_orders():
    """All four-vertex strongly connected digraphs, both unit and weighted."""
    vertices = range(4)
    pairs = [(i,j) for i in vertices for j in vertices if i != j]
    orders = tuple(permutations(vertices))
    examined = 0
    cuts = 0
    for code in range(1 << len(pairs)):
        arcs = [(u,v,j) for j,(u,v) in enumerate(pairs) if code >> j & 1]
        # Nonempty proper sets must all have positive outgoing cost.
        if any(not any(mask >> u & 1 and not (mask >> v & 1) for u,v,_ in arcs)
               for mask in range(1,15)):
            continue
        examined += 1
        for weighted in (False, True):
            data = [(u,v,2**j if weighted else 1) for u,v,j in arcs]
            volumes = [sum(c for a,b,c in data if a == u) for u in vertices]
            total = sum(volumes)
            other = total - max(volumes)
            best, order = min((sum(c for a,b,c in data if p.index(a)>p.index(b)),p)
                              for p in orders)
            volume = {}
            cost = {}
            for mask in range(1,15):
                z = sum(volumes[i] for i in vertices if mask >> i & 1)
                volume[mask] = min(z,total-z)
                cost[mask] = sum(c for u,v,c in data if mask >> u & 1 and not (mask >> v & 1))
            suffixes = [sum(1 << i for i in order[k:]) for k in (1,2,3)]
            assert max(cost[j] for j in suffixes) <= best
            assert 2*max(volume[j] for j in suffixes) >= other
            assert 1 <= min(volume.values()) and max(volume.values()) <= other
            cuts += len(volume)
    assert examined == 1606
    print(f"Orders: {examined} strongly connected digraphs, {cuts} weighted or unit cuts.")


def centers():
    """All radius intervals and center orders in one directed metric."""
    sites = (0, 1, 4, 5, 10, 12)
    n = 24
    k = len(sites)
    # Distances are in units of 1/32. The other vertices are all far away.
    def dist(i,j):
        if i == j:
            return 0
        if i < j < k:
            return sites[j]-sites[i]
        return 32
    assert all(dist(i,j)+dist(j,h) >= dist(i,h) for i,j,h in product(range(n),repeat=3))
    assert all(dist(i,j)+dist(j,i) >= 32 for i,j in permutations(range(n),2))
    assert all(sum(dist(i,j)<=8 for j in range(n)) <= 5*n/8 for i in range(k))
    short = [(x,y) for x,y in permutations(range(k),2) if dist(x,y)<32]
    sorted_centers = {x: sorted(range(k),key=lambda j:(dist(j,x),j)) for x in range(k)}
    hit = Counter()
    visited = 0
    stops = set()
    for order in permutations(range(k)):
        for radius in range(4,8):
            # Distances are integral so [r,r+1) suffices here.
            covered = set()
            owner = {}
            for stop,j in enumerate(order,1):
                for v in range(n):
                    if dist(j,v) <= radius:
                        covered.add(v)
                        owner.setdefault(v,j)
                if len(covered) >= n/8:
                    break
            assert n/8 <= len(covered) <= 3*n/4
            for x,y in short:
                if x not in covered or y in covered:
                    continue
                c = owner[x]
                assert dist(c,x) <= radius < dist(c,y)
                rank = 1 + sorted_centers[x].index(c)
                assert all(order.index(c)<=order.index(i) for i in sorted_centers[x][:rank])
                hit[x,y] += 1
            visited += 1
            stops.add(stop)
    harmonic = sum(Fraction(1,i) for i in range(1,k+1))
    assert len(stops)>1
    assert any(hit[e]>0 and dist(*e)==1 for e in short)
    for e in short:
        assert Fraction(hit[e],visited) <= Fraction(dist(*e),4)*harmonic
    print(f"Centers: {visited} order and radius cases, {len(short)} short arcs, {len(stops)} stopping positions.")


def switches():
    """Test the projection to terminal cuts and deletion of short cycles."""
    n = 6
    # Each triple gives its type, distinct inputs and distinct outputs.
    spec = [(1,(0,1),(1,2)), (1,(0,1),(2,3)), (1,(2,3),(4,5)),
            (1,(4,5),(0,1)), (2,(0,2,4),(1,3,5)), (2,(1,3,5),(0,2,4))]
    def cycles(selection):
        adj = {}
        for i,(j,tails,heads) in enumerate(selection):
            a,b = n+2*i,n+2*i+1
            for u in tails:
                adj.setdefault(u,[]).append((a,0))
            adj[a] = [(b,j)]
            adj[b] = [(v,0) for v in heads]
        result = Counter()
        def walk(start,v,path,length):
            for w,t in adj[v]:
                if w == start:
                    result[length+t] += 1
                elif w>start and w not in path:
                    walk(start,w,path|{w},length+t)
        for start in range(n):
            walk(start,start,{start},0)
        return result
    before = cycles(spec)
    after = cycles(spec[1:])
    assert min(before)==1 and min(after)==3
    assignments = 0
    for mask in range(1,(1<<n)-1):
        count = 0
        costs = []
        for _,tails,heads in spec[1:]:
            a = sum((mask>>v)&1 for v in tails)
            b = sum(1-((mask>>v)&1) for v in heads)
            count += int(a>0 and b>0)
            costs.append([a*(1-x)+x*(1-y)+b*y for x,y in product((0,1),repeat=2)])
        assert count > 0
        trial = [sum(w) for w in product(*costs)]
        assert min(trial)==count
        assignments += len(trial)
    print(f"Switches: {assignments} placements, {sum(before.values())} cycles before and {sum(after.values())} after removal.")


def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for j in range(n+1):
            for rest in compositions(n-j,k-1):
                yield (j,)+rest


def equal_cycles():
    """Section 15 on a small graph, keeping the cases with four or more branches."""
    m = 12
    assert all(m*log(i+1)/(100*i)<1 for i in range(1,m+1))
    cases = 0
    tests = 0
    for t in range(4,m+1):
        # Two arcs per path. The four categories are the bits at its two endpoints.
        paths = m+(m+2)*t
        total = 2*paths
        den = [tuple(total*v for v in denominators(i/total)) for i in range(total+1)]
        good = [float("inf")]*6
        bad = [float("inf")]*6
        for r,s in product((0,1),repeat=2):
            for counts in compositions(t,4):
                cnt = [0]*4
                cnt[2*s+r] = m
                for ab,multiplicity in enumerate(counts):
                    a,b = divmod(ab,2)
                    cnt[2*r+a] += multiplicity
                    cnt[ab] += m*multiplicity
                    cnt[2*b+s] += multiplicity
                outside,enter,leave,inside = cnt
                assert sum(cnt)==paths
                affected = t-counts[r*3]
                for z in range(paths+1):
                    volume = z+inside+leave
                    if volume==0 or volume==total:
                        continue
                    # At fixed z, put intermediates on inside-inside paths first.
                    # Cross paths have a fixed cost independent of placement.
                    misaligned = max(0,inside-z,z-(paths-outside))
                    cost = leave+misaligned
                    safe = (r==s and 1<=affected<t and not misaligned and cost>=affected)
                    target = good if safe else bad
                    for i,divisor in enumerate(den[volume]):
                        if cost < target[i]*divisor:
                            target[i] = cost/divisor
                    cases += 1
        for permitted,forbidden in zip(good,bad):
            assert permitted*(1+1e-9)<forbidden and forbidden<float("inf")
            tests += 1
    print(f"Equal lengths: {cases} compressed cut cases, {tests} strict comparisons.")


def leaders():
    """A small weighted example, checking all ties and both cut directions."""
    from functools import lru_cache
    start = tuple(range(6))
    seen = 0

    @lru_cache(None)
    def recurse(indices):
        nonlocal seen
        count = len(indices)
        if not count:
            return (0,0)
        middle = [32*2**i for i in indices]
        total = 3+sum(middle)+2*count
        best = [float("inf")]*2
        options = [set(),set()]
        for r,s in product((0,1),repeat=2):
            for states in product(range(4),repeat=count):
                volume = 3*s+r*count
                cost = 3*s*(1-r)
                intact = []
                for i,w,ab in zip(indices,middle,states):
                    a,b = divmod(ab,2)
                    volume += a*w+b
                    cost += r*(1-a)+a*w*(1-b)+b*(1-s)
                    if r==a==b==s:
                        intact.append(i)
                if not (0<volume<total):
                    continue
                seen += 1
                assert cost>0
                for f,divisor in enumerate(denominators(volume/total)[-2:]):
                    score = cost/(total*divisor)
                    candidate = (cost,tuple(intact),r!=s)
                    if score<best[f]*(1-1e-12):
                        best[f] = score
                        options[f] = {candidate}
                    elif abs(score-best[f])<=best[f]*1e-12:
                        options[f].add(candidate)
        results = []
        for cost,rest,separate in options[0] | options[1]:
            if count>=4:
                assert not separate
            assert len(rest)<count
            lo,hi = recurse(rest)
            results.extend((cost+lo,cost+hi))
        return min(results),max(results)

    lo,hi = recurse(start)
    assert 3<lo<=hi
    print(f"Weighted paths: {seen} cuts, optimum 3, computed cost range {lo} to {hi}.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain active.")
    cuts_and_orders()
    centers()
    switches()
    equal_cycles()
    leaders()
