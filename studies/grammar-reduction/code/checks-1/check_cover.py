"""Independent small enumerations for the path constraints and the rounding."""
from itertools import combinations, product
from collections import Counter
import json
from random import Random

from overlap import prepare, solve, grid


def costs(rows,gap):
    """Choose an exact split per string and minimize the union of paid names."""
    answers = [set()]
    for r in rows:
        choices = []
        for j in range(max(0,len(r)-gap)+1):
            key = set()
            if j:
                key.add((0,r[:j]))
            if j+gap < len(r):
                key.add((1,r[j+gap:]))
            choices.append(key)
        answers = [a | b for a in answers for b in choices]
    return min(map(len,answers))


def opt(rows,gap):
    """Minimum overlapping dictionary by deletion of dominated choices."""
    alternatives = {frozenset()}
    for r in rows:
        choices = []
        for a in range(len(r)+1):
            for b in range(len(r)+1):
                if a+b+gap < len(r):
                    continue
                row = set()
                if a:
                    row.add((0,r[:a]))
                if b:
                    row.add((1,r[-b:]))
                choices.append(frozenset(row))
        new = {s|t for s in alternatives for t in choices}
        best = set()
        for z in sorted(new,key=len):
            if len(z)>len(rows):
                continue
            if not any(t<=z for t in best):
                best.add(z)
        alternatives = best
    return min(map(len,alternatives))


def independent(rows,gap,selected):
    return all(any((not p or (0,r[:p]) in selected)
                   and (not q or (1,r[-q:]) in selected)
                   and p+q+gap>=len(r)
                   for p in range(len(r)+1)
                   for q in range(len(r)+1)) for r in rows)


def main():
    rng = Random(512)
    stats = Counter()
    small = [r for m in (1,2,3) for r in product((0,1),repeat=m)]
    problems = [list(r) for k in (1,2,3) for r in combinations(small,k)]
    for _ in range(32):
        problems.append(rng.sample(small,4))
    # A strict advantage from overlaps. Both crossing positions can be needed.
    problems += [[tuple(w) for w in ("abc","abed","xxbc","xxbed")]]
    for rows in problems:
        for gap in (0,1,2):
            enc = solve(rows,gap)
            exact = opt(rows,gap)
            disjoint = costs(rows,gap)
            assert independent(rows,gap,enc.selected)
            assert exact <= len(enc.selected) <= 8*exact
            assert exact <= disjoint <= len(rows)
            assert enc.guess <= 2*exact
            stats["optima"] += 1
            stats["strict_overlap_gain"] += int(exact<disjoint)
            stats["doubled"] += enc.doublings
            if sum(map(len,rows))<=5:
                _,entries,_,tests = prepare(rows,gap)
                for m in range(1<<len(entries)):
                    chosen = {k for j,k in enumerate(entries) if m>>j&1}
                    assert independent(rows,gap,chosen)==all(any(m>>x&1 for x in p) for p in tests)
                    stats["subsets"]+=1
    for _ in range(2000):
        n = rng.randrange(1,35)
        parents = [rng.randrange(-1,i) for i in range(n)]
        w = rng.randrange(1,73)
        widths = [rng.randrange(1,3*w+1) for i in range(n)]
        selected = grid(parents,widths,w)
        origins = []
        for i in range(n):
            j = parents[i]
            origins.append(origins[j]+widths[j] if j>=0 else 0)
        hits = [{i for i,x in enumerate(origins) if (h-x)%w<widths[i]} for h in range(w)]
        assert selected in hits and len(selected)==min(map(len,hits))
        stats["grid_tests"]+=1
    # Force a weight adjustment even when the small exact cases need few.
    for n in (4,10,19,32):
        words = [tuple([i]*n) for i in range(n)]
        enc = solve(words,0)
        assert independent(words,0,enc.selected)
        assert enc.doublings>0
        stats["doubled"]+=enc.doublings
    print(json.dumps(dict(sorted(stats.items())),indent=2))


if __name__=="__main__":
    main()
