"""Adversarial checks of projections, carrier orders and the coarse continuation.

The regular checks allow every nonshort core. The selected projections can
therefore be examined without implementing any particular priority rule.
All occurrences of each projection are used, with no choice of attractor.
"""

from collections import Counter,defaultdict
from functools import lru_cache
from random import Random

from direct_spectrum import cyclic_label,period_of


def locators(text):
    @lru_cache(None)
    def positions(w):
        out = []
        start = 0
        while True:
            p = text.find(w,start)
            if p < 0:
                return out
            out.append(p)
            start = p+1
    return positions


def flag(seq,u):
    return not period_of(seq[2*u:6*u],u)


def repeat(c,i,r):
    return bytes(c[(i+t)%len(c)] for t in range(r))


def grids(u,core,rev=False):
    """Actual words from which all endpoint and length data are read back."""
    rng = Random(155+u)
    width = 16*u
    v = len(core)
    sep = bytes([251,252,253,254])
    left = []
    right = []
    for i in range(9):
        a = bytearray([20]*width)
        b = bytearray([21]*width)
        a[-(2+i//3)] = 40+i%3
        b[2+(i%3)] = 45+i//3
        left.append(bytes(a))
        right.append(bytes(b))
    records = []
    periodic = len(core) <= u
    for i in range(9):
        for j in (i,(5*i+3)%9,(4*i+1)%9):
            for d in ((8*u,14*u+1,29*u+1) if periodic else (0,)):
                block = repeat(core,(i+j)%v,d) if periodic else core
                records.append(left[i]+block+right[j])
    if periodic:
        # A single pair with many quotients and a common phase at each end.
        for q in range(8*u//v+1,(30*u)//v):
            records.append(left[0]+repeat(core,0,q*v)+right[0])
        records += [left[0]+repeat(core,0,50*u)+right[0],
                    left[1]+repeat(core,0,6*u)+right[1]]
    else:
        # Change an outside letter of U but preserve the 6u anchor patch.
        records += [left[0]+bytes([x])+core[1:]+right[j]
                    for x in (7,8) for j in (2,6)]
    rng.shuffle(records)
    word = bytes([99])*(130*u)+sep.join(records)+bytes([99])*(130*u)
    return word[::-1] if rev else word


def contexts(word,u,core,periodic):
    b = 16*u
    g = set()
    if not periodic:
        for a in locators(word)(core):
            g.add(((0,word[a-b:a]),(0,word[a+8*u:a+8*u+b]),8*u))
        return sorted(g)
    v = len(core)
    for a in range(b,len(word)-b-8*u+1):
        i = next((i for i,c in enumerate(core)
                  if word[a]==c and word[a-1]!=core[(i-1)%v] and
                  word[a:a+8*u]==repeat(core,i,8*u)),None)
        if i is None:
            continue
        e = a+8*u
        while word[e] == core[(i+e-a)%v]:
            e += 1
        if e-a < 30*u+v:
            g.add(((i,word[a-b:a]),((i+e-a)%v,word[e:e+b]),e-a))
    return sorted(g)


def narrow(library,x,k,periodic,left):
    i,flank = x
    for length in range(int(periodic),len(flank)+1):
        def proj(w):
            return w[len(w)-length:] if left else w[:length]
        t = proj(flank)
        ids = [j for j,(e,w) in enumerate(library) if e==i and proj(w)==t]
        if len(ids)<=k:
            assert ids and max(ids)-min(ids)<k
            return t
    raise AssertionError("Full label was not unique")


def audit(word,u,core,total):
    b = 16*u
    periodic = len(core)<=u
    v = len(core)
    g = contexts(word,u,core,periodic)
    left = sorted({L for L,R,r in g},key=lambda x:(x[0],x[1][::-1]))
    right = sorted({R for L,R,r in g})
    find = locators(word)
    assert g
    width = max(len(left),len(right),max(r//v for L,R,r in g)+1 if periodic else 1)
    # For the forward and central directions. Checking reversed data tests the other side.
    k = 2
    while k < 2*width:
        occupied = {}
        for x,y,length in g:
            q = length//v if periodic else 0
            if k>=min(len(left),len(right)) and q<k:
                continue
            key = left.index(x)//k,right.index(y)//k,q//k
            occupied[key] = x,y,length
        token_cells = defaultdict(set)
        node_cells = defaultdict(set)
        for cell,(x,y,r) in occupied.items():
            total['active cells'] += 1
            P = narrow(left,x,k,periodic,True)
            S = narrow(right,y,k,periodic,False)
            block = repeat(core,x[0],r) if periodic else core
            if periodic:
                assert P and S and (x[0]+r)%v==y[0]
            for start in find(P+block+S):
                a = start+len(P)
                L,R = (x[0],word[a-b:a]),(y[0],word[a+r:a+r+b])
                assert (L,R,r) in g
                assert abs(left.index(L)//k-cell[0])<=1
                assert abs(right.index(R)//k-cell[1])<=1
                for p in range(start,a+r+len(S)):
                    token_cells[p,a].add(cell)
                    if periodic and p >= a+r//2:
                        continue
                    if not periodic and p >= a+7*u:
                        continue
                    if periodic and p >= a-1 and cell[2]>0:
                        total['direct length'] += 1
                        assert a-1 <= p <= a+r and k<=r//v
                        continue
                    if periodic and p>=a-1:
                        total['phase root'] += 1
                        assert cell[2]==0
                        fine = word[p+1:p+1+u]
                        coarse = word[p+1:p+1+128*u]
                        tail = word[a+r-4*u:a+r]+R[1]
                        assert tail in coarse
                        for j in find(tail):
                            assert word[j+4*u] != core[R[0]]
                            assert word[j:j+4*u]==repeat(core,R[0]-4*u,4*u)
                        assert all(fine in repeat(core,i,8*u) for i,F in left)
                        branch = tuple(range(len(left)))
                    elif periodic:
                        total['periodic exterior'] += 1
                        carrier = word[p+1:a]
                        assert carrier and carrier[-1] != core[(L[0]-1)%v]
                        branch = tuple(j for j,(i,F) in enumerate(left) if i==L[0] and F.endswith(carrier))
                        passage = carrier+block+R[1]
                        assert word[p+1:p+1+128*u].startswith(passage)
                        for o in find(passage):
                            cut = o+len(carrier)
                            assert ((x[0],word[cut-b:cut]),R,r) in g
                        fine = word[p+1:p+1+u]
                        assert all(fine in left[j][1]+block[:8*u] for j in branch)
                    else:
                        if p < a+u:
                            total['regular forward'] += 1
                            carrier = word[p+1:a+8*u]
                            fine = word[p+1:p+1+u]
                            assert word[p+1:p+1+128*u].startswith(carrier+R[1])
                        else:
                            total['regular middle'] += 1
                            carrier = core
                            fine = word[p-u:p+1+u]
                            assert carrier+R[1] in word[p-128*u:p+1+128*u]
                        assert len(carrier)>=7*u
                        branch = tuple(j for j,(i,F) in enumerate(left) if (F+core).endswith(carrier))
                        assert all(fine in left[j][1]+core for j in branch)
                        for o in find(carrier+R[1]):
                            end = o+len(carrier)
                            actual = word[end-8*u:end]
                            assert flag(actual,u)
                            assert actual[u:7*u]==core[u:7*u]
                            total['other core occurrences'] += int(actual!=core)
                    assert len(branch)>=k and branch[-1]-branch[0]+1==len(branch)
                    assert left.index(L) in branch
                    node_cells[branch,R,cell[2]].add(cell)
        if token_cells:
            total['largest cell reuse'] = max(total['largest cell reuse'],max(map(len,token_cells.values())))
            assert all(len(cells)<=9 for cells in token_cells.values())
        for (node,R,q) in node_cells:
            cells = set()
            for (small,R2,q2),add in node_cells.items():
                if R2==R and q2==q and node[0]<=small[0] and small[-1]<=node[-1]:
                    cells.update(add)
            assert k*len(cells)<=15*len(node)
            total['subtree tests'] += 1
        k *= 2


if __name__ == '__main__':
    tally = Counter()
    for u,core in [(1,bytes([1,2,1,3,2,4,2,1])),(1,bytes([1])),(2,bytes([1,2])),(4,bytes([1,2,1]))]:
        for rev in (False,True):
            word = grids(u,core,rev)
            actual = core[::-1] if rev else core
            if len(core)<=u:
                actual = cyclic_label(actual,len(core))[0]
            audit(word,u,actual,tally)
    assert all(tally[k]>0 for k in ('other core occurrences','regular middle','periodic exterior',
                                    'phase root','direct length'))
    print(dict(tally))
