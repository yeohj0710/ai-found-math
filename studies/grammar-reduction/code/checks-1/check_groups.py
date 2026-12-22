"""Direct feasibility and integer minimum checks for arbitrary groups."""
from collections import Counter
from itertools import combinations,product
from random import Random
import json

from group_cover import buy


def universe(parent):
    out=set()
    for i in range(len(parent)):
        path=set()
        while i>=0:
            path.add(i)
            out.add(frozenset(path))
            i=parent[i]
    return sorted(out,key=lambda x:(len(x),sorted(x)))


def audit(parent,tests,groups,stats,exact=True):
    got=buy(parent,tests,groups)
    def ok(ids):
        hit=set().union(*(groups[i] for i in ids))
        return all(r & hit for r in tests)
    assert ok(got.bought)
    if exact:
        opt=next(k for k in range(len(groups)+1)
                 if any(ok(ids) for ids in combinations(range(len(groups)),k)))
        assert opt<=len(got.bought) and got.guess<=2*opt
        stats["minima"]+=1
    stats["cases"]+=1
    stats["greedy"]+=got.greedy
    stats["alterations"]+=got.added
    stats["max_group"]=max(stats["max_group"],max(map(len,groups)))
    stats["trials"]+=got.attempts
    stats["requirements"]+=len(tests)


def main():
    rng=Random(86024)
    stats=Counter()
    for n in range(1,11):
        for _ in range(80):
            parent=[rng.randrange(-1,i) for i in range(n)]
            paths=universe(parent)
            tests=[rng.choice(paths)|rng.choice(paths) for j in range(rng.randrange(1,20))]
            count=rng.randrange(2,12)
            groups=[set(rng.sample(range(n),rng.randint(1,min(5,n)))) for _ in range(count)]
            for i in range(n):
                groups[rng.randrange(count)].add(i)
            audit(parent,tests,groups,stats)
    # All nonempty families on three vertices, plus neutral padding.
    for parent in product(*[range(-1,i) for i in range(3)]):
        paths=universe(parent)
        alltests=list({a|b for a in paths for b in paths})
        for groupset in range(1,128):
            groups=[{i for i in range(3) if j>>i&1} for j in range(1,8) if groupset>>(j-1)&1]
            if len(set().union(*groups))<3:
                continue
            tests=[a for a in alltests if len(a)>1]
            audit(parent,tests,groups,stats)
    for n in (26,48,66):
        parent=[rng.randrange(-1,i) for i in range(n)]
        paths=universe(parent)
        groups=[set(rng.sample(range(n),rng.randrange(1,13))) for _ in range(n)]
        groups.extend({i} for i in range(n))
        for _ in range(12):
            tests=[rng.choice(paths)|rng.choice(paths) for j in range(40)]
            audit(parent,tests,groups,stats,False)
    assert min(stats["alterations"],stats["greedy"])>0
    print(json.dumps(dict(sorted(stats.items())),indent=2))


if __name__=="__main__":
    main()
