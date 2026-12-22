"""Finite checks for the exact-size counting argument."""
from collections import defaultdict,Counter
from itertools import product,groupby
from random import Random


def requirements(text):
    marks = defaultdict(int)
    for start in range(len(text)):
        mask = 0
        for end in range(start,len(text)):
            mask |= 1 << end
            marks[text[start:end+1]] |= mask
    return tuple(sorted(set(marks.values()),key=int.bit_count))


def covers(req,subset):
    return all(subset & s for s in req)


def zero_runs(text):
    i = 0
    result = []
    for x,g in groupby(text):
        length = len(list(g))
        if not x:
            result.append((length,i))
        i += length
    return sorted(result,reverse=True)


def test_shrinking():
    count = Counter()
    for q,maxlen in ((2,10),(3,7)):
        for n in range(2,maxlen+1):
            for text in product(range(q),repeat=n):
                runs = zero_runs(text)
                if not runs or runs[0][0]<2 or (len(runs)>1 and runs[0][0]==runs[1][0]):
                    continue
                length,a = runs[0]
                end = a+length-1
                before = requirements(text)
                after = requirements(text[:end]+text[end+1:])
                count['words'] += 1
                smallest = n
                small_new = n
                for mask in range(1,1<<n):
                    if mask < 1<<(n-1) and covers(after,mask):
                        small_new = min(small_new,mask.bit_count())
                    if not covers(before,mask):
                        continue
                    mapped = (mask & ((1<<end)-1)) | ((mask>>end)<<(end-1))
                    assert covers(after,mapped)
                    smallest = min(smallest,mask.bit_count())
                    count['mapped attractors'] += 1
                assert small_new <= smallest
    print(dict(count))


def canonical(word):
    return min(word[j:]+word[:j] for j in range(len(word)))


def generate(q,ell,rnd):
    root = (0,)*(ell-1)
    order = {}
    choices = Counter()
    if q == 2:
        for v in product(range(q),repeat=ell-1):
            if v and v[0]:
                choices[canonical(v)] += 1
    head = root
    labels = []
    branch = 0
    while True:
        if head not in order:
            if head == root:
                available = list(range(1,q))
                rnd.shuffle(available)
                row = [0]+available
            elif q >= 3:
                row = list(range(1,q))
                rnd.shuffle(row)
                row.append(0)
            elif head[0]:
                key = canonical(head)
                choices[key] -= 1
                if choices[key]:
                    row = [0,1] if rnd.randrange(2) else [1,0]
                    branch += 1
                else:
                    row = [1,0]
            else:
                row = [1,0]
            order[head] = row
        if not order[head]:
            break
        x = order[head].pop(0)
        labels.append(x)
        head = (head+(x,))[1:]
    assert head == root and len(labels)==q**ell
    line = tuple(labels)
    full = line+line[:ell-1]
    assert len({full[j:j+ell] for j in range(len(line))})==len(line)
    rotated = root+line[:len(line)-ell+1]
    assert rotated[:ell] == (0,)*ell
    return rotated,branch


def test_tours():
    rnd = Random(726367)
    count = Counter()
    for q,top in ((2,10),(3,6),(4,5),(8,3)):
        for ell in range(1,top+1):
            for _ in range(10):
                cyclic,branches = generate(q,ell,rnd)
                N = len(cyclic)
                count['Euler tours'] += 1
                count['edge traversals'] += N
                count['free binary choices'] += branches
                if N < ell+2:
                    continue
                m = (N-ell)//2
                X = cyclic[ell:ell+m][::-1]
                Y = cyclic[ell+m:][::-1]
                assert X[-1] and Y[0]
                t = X+(0,)*ell+Y
                assert len({t[i:i+ell] for i in range(N-ell+1)})==N-ell+1
                assert zero_runs(t)[0][0] == ell
                if N <= 16:
                    gamma = []
                    for j in range(len(Y)+1):
                        text = X+(0,)*(N-m-j)+Y[:j]
                        req = requirements(text)
                        best = min(mask.bit_count() for mask in range(1,1<<N) if covers(req,mask))
                        gamma.append(best)
                    assert all(y<=x+1 for x,y in zip(gamma,gamma[1:]))
                    assert gamma[-1]>=N//ell
                    count['interpolations'] += 1
    print(dict(count))


if __name__ == '__main__':
    test_shrinking()
    test_tours()
