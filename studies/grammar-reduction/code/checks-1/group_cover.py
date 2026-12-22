"""Cover unions of two vertical paths with groups of at most d vertices."""
from dataclasses import dataclass
from overlap import approximate_weights,grid


@dataclass
class Purchases:
    bought: set
    guess: int
    attempts: int
    greedy: int
    added: int


def buy(parent,tests,groups):
    """Each test is a union of at most two contiguous ancestor paths.

    Groups are arbitrary sets of vertices indexed from zero. Return group ids.
    All grid and weight computations are integer operations.
    """
    if not tests:
        return Purchases(set(),0,0,0,0)
    members=[set() for v in parent]
    for i,part in enumerate(groups):
        for x in part:
            members[x].add(i)
    constraints=sorted({tuple(sorted({i for x in path for i in members[x]})) for path in tests})
    assert all(constraints)
    d=max(map(len,groups))
    g,x,total,attempts=approximate_weights(len(groups),constraints)
    lengths=[sum(x[j] for j in part) for part in members]
    bad={}
    for v in range(len(parent)):
        mass=0
        hit=set()
        y=v
        while y>=0 and 8*g*mass<total:
            fresh=members[y]-hit
            mass+=sum(x[j] for j in fresh)
            hit.update(fresh)
            y=parent[y]
        if 8*g*mass>=total:
            bad[v]=hit
    bought=set()
    while True:
        remaining=sum(lengths[v] for v in bad)
        if remaining<=total:
            break
        gains=[0]*len(groups)
        for v,hit in bad.items():
            for j in hit:
                gains[j]+=lengths[v]
        i=max(range(len(groups)),key=gains.__getitem__)
        assert gains[i]*8*g>=remaining and i not in bought
        bought.add(i)
        bad={v:hit for v,hit in bad.items() if i not in hit}
    greedy=len(bought)
    assert greedy<=8*g*(1+d.bit_length())
    widths=[8*g*a if v in bad else 0 for v,a in enumerate(lengths)]
    assert sum(widths)<=8*g*total
    selected=grid(parent,widths,total)
    for v in sorted(selected):
        bought.add(min(members[v]))
    assert all(any(j in bought for j in C) for C in constraints)
    assert len(bought)<=greedy+8*g
    return Purchases(bought,g,attempts,greedy,len(bought)-greedy)
