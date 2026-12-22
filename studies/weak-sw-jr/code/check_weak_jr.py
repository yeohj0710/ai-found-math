"""Small exact tests for weak-SW-JR. Python 3.9+, standard library.
Masks in each block: 1 and 2 are unelected alternatives, 4 is the winner.
Every ballot is a tuple of approval masks. Repeated ballots are distinct voters.
"""
from itertools import combinations, product
from random import Random


def ensure(condition, detail):
    if not condition:
        raise ValueError(detail)


def graphs(n):
    pairs = list(combinations(range(n), 2))
    for vector in product((False, True), repeat=len(pairs)):
        yield [e for e, used in zip(pairs, vector) if used]


def ballot(k, i, j):
    x = [3] * k
    x[i] = 1
    x[j] = 2
    return tuple(x)


def cut_election(n, edges, t):
    m = len(edges)
    k = max(n+n%2,6*m+4)
    deg = [0]*k
    for u,v in edges:
        deg[u] += 1
        deg[v] += 1
    q = max(t,max(deg))
    rows = [ballot(k,u,v) for i,j in edges for u,v in ((i,j),(j,i))]
    tokens = [i for i in range(k) for _ in range(q-deg[i])]
    half = len(tokens)//2
    for h,(a,b) in enumerate(zip(tokens[:half],tokens[half:])):
        ensure(a!=b and h < 2**(k-3),"token pairing or code")
        bits = iter([5+((h>>j)&1) for j in range(k-2)])
        r = tuple(4 if i in (a,b) else next(bits) for i in range(k))
        rows.extend((r,tuple(4 if x==4 else 11-x for x in r)))
    return rows,q


def verify_promises(rows, t):
    k = len(rows[0])
    ensure(len(rows) == k*t, "quota")
    ensure(len(set(rows))==len(rows), "repeated voter pattern")
    for row in rows:
        ensure(len(row)==k and set(row) <= {1,2,3,4,5,6}, "approval range")
        ensure(sum(x in (1,2,4) for x in row)==2, "two singleton blocks")
    tallies = set()
    for col in set(zip(*rows)):
        a,b,w = [sum(bool(x & s) for x in col) for s in (1,2,4)]
        ensure(w*3>2*len(rows) and w>a==b, "winner support")
        ensure(sum(x in (1,2,4) for x in col)==2*t,"singleton count")
        tallies.add((a,b,w))
    ensure(len(tallies)==1,"block symmetry")


def unrepresented(rows):
    return [r for r in rows if not any(x & 4 for x in r) and all(r)]


def direct(rows):
    # Check the voter-group definition, independent of words or graph edges.
    k = len(rows[0])
    q = (len(rows)+k-1)//k
    candidates = unrepresented(rows)
    # A subset of a violating group of size exactly q is also a violation.
    for g in combinations(candidates, q):
        for col in zip(*g):
            common = 7
            for x in col:
                common &= x
            if not common:
                break
        else:
            return True
    return False


def word_bound(rows):
    active = unrepresented(rows)
    if not active:
        return 0
    indices = [i for i,col in enumerate(zip(*active)) if any(x!=3 for x in col)]
    return max(sum(all(r[i] & bit for i,bit in zip(indices,bits)) for r in active)
               for bits in product((1,2),repeat=len(indices)))


def clique_election(n, edges, t):
    missing = sorted(set(combinations(range(n),2))-set(edges))
    k = max(n,len(missing))
    rows = [[3]*k for _ in range(n)]
    for i,(a,b) in enumerate(missing):
        rows[a][i], rows[b][i] = 1,2
    return [tuple(r) for r in rows] + [(4,)*k]*(k*t-n)


def one_restriction(rows):
    fixed = {}
    answer = 0
    for row in unrepresented(rows):
        partial = [(i,x) for i,x in enumerate(row) if x!=3]
        ensure(len(partial)<=1, "promise")
        if not partial:
            answer += 1
        else:
            i,x = partial[0]
            fixed.setdefault(i,[0,0])[x-1] += 1
    return answer+sum(map(max,fixed.values()))


def main():
    c=g=direct_tests=0
    for n in range(1,6):
        for edges in graphs(n):
            optimum=max(sum(x[i]!=x[j] for i,j in edges) for x in product((0,1),repeat=n))
            for t in range(1,len(edges)+1):
                rows,q=cut_election(n,edges,t)
                verify_promises(rows,q)
                ensure((optimum>=q)==(optimum>=t),'quota change')
                ensure(word_bound(rows)==optimum, ("cut value",n,edges,t))
                c+=1
                if n<=4:
                    ensure(direct(rows)==(optimum>=t), ("cut decision",n,edges,t))
                    direct_tests+=1
            for t in range(1,n+1):
                target=any(all(p in edges for p in combinations(s,2))
                           for s in combinations(range(n),t))
                ensure(direct(clique_election(n,edges,t))==target,("clique",n,edges,t))
                g+=1
    rng=Random(41)
    for _ in range(500):
        k=rng.randrange(1,8)
        rows=[]
        for j in range(rng.randrange(1,18)):
            r=[3]*k
            r[rng.randrange(k)]=rng.choice((0,1,2,3,4,5,6,7))
            rows.append(tuple(r))
        ensure(one_restriction(rows)==word_bound(rows), "one restriction")
    print("All checks passed")
    print("Cut elections",c,"direct subset tests among them",direct_tests)
    print("Clique elections",g,"one-restriction profiles",500)


if __name__=='__main__':
    main()
