"""Reconstruct the 24-word base spectrum by successive one-symbol joins."""
from collections import defaultdict
from itertools import product
from spectrum import BASE, spectrum, put_tree, get_tree


def sides(old):
    groups = defaultdict(lambda:(set(),set()))
    for word in old:
        groups[word[1:]][0].add(word[0])
        groups[word[:-1]][1].add(word[-1])
    for key in sorted(groups):
        left,right = groups[key]
        yield key,sorted(left),sorted(right)


def write_base(out,text):
    letters = sorted(set(text))
    out.positive(len(letters))
    previous = 0
    for x in letters:
        out.positive(x-previous)
        previous = x
    old = [(x,) for x in [0]+letters]
    for size in range(2,BASE+1):
        new = spectrum(text,size)
        edges = defaultdict(set)
        for word in new:
            edges[word[1:-1]].add((word[0],word[-1]))
        for key,left,right in sides(old):
            a,b = len(left),len(right)
            if min(a,b)==1:
                continue
            if a*b<=4*(a+b):
                for pair in product(left,right):
                    out.put(int(pair in edges[key]),1)
            else:
                X = {x:i for i,x in enumerate(left)}
                Y = {y:i for i,y in enumerate(right)}
                put_tree(out,(a,b),{(X[x],Y[y]) for x,y in edges[key]})
        old = new


def read_base(inp):
    old = [(0,)]
    for _ in range(inp.positive()):
        old.append((old[-1][0]+inp.positive(),))
    for size in range(2,BASE+1):
        new = []
        for key,left,right in sides(old):
            a,b = len(left),len(right)
            if min(a,b)==1:
                ends = product(left,right)
            elif a*b<=4*(a+b):
                ends = ((x,y) for x,y in product(left,right) if inp.get(1))
            else:
                ends = ((left[i],right[j]) for i,j in get_tree(inp,(a,b)))
            new.extend((x,)+key+(y,) for x,y in ends)
        old = new
    return old
