"""Second decoder, written directly from the sets of distinct length-m words.

No code from the pool decoder is imported. Uses explicit substring comparison,
trial periods and rotations, a binary string cursor and interval subdivision.
This slow variant is for independent checks of small instances.
"""

from math import isqrt
from itertools import product


def period_of(word,u):
    return next((v for v in range(1,u+1) if word[v:] == word[:-v]),0)


def cyclic_label(word,v):
    alphabet = word[:v]
    shifted = [alphabet[j:]+alphabet[:j] for j in range(v)]
    core = min(shifted)
    return core, next(i for i in range(v) if core[i:]+core[:i] == alphabet)


def trial_prime(n):
    return next(q for q in range(2*n+1,4*n) if all(q%i for i in range(2,isqrt(q)+1)))


def literal_spectrum(text,m):
    data = (0,)*(m-1)+tuple(text)+(0,)*(m-1)
    return {(0,)*m} | {data[j:j+m] for j in range(len(text)+m-1)}


def is_anchor(U,u,order):
    t = 2*u
    windows = [U[i:i+4*u] for i in range(4*u+1)]
    short = [period_of(w,u) for w in windows]
    if bool(short[t-1]) != bool(short[t]):
        return True
    if short[t]:
        return False
    for first in (t,t-u+1):
        if any(short[first:first+u]):
            continue
        if order[windows[t]] == min(order[x] for x in windows[first:first+u]):
            return True
    return False


def labels(vocabulary,u,prime,poly,allowed=None):
    """Derive the two lists from one word-end at a time."""
    short_names = sorted({x[:4*u] for x in vocabulary}) if allowed is None else []
    order = {}
    for i,w in enumerate(short_names):
        h = sum(c*i**d for d,c in enumerate(reversed(poly))) % prime
        order[w] = (h,i)
    groups = {}
    for word in vocabulary:
        for side in (0,1):
            U = word[:8*u] if side else word[-8*u:]
            outer = word[8*u:] if side else word[:-8*u]
            if (is_anchor(U,u,order) if allowed is None else U in allowed):
                groups.setdefault((0,U),[set(),set()])[side].add((0,outer))
            v = period_of(U,u)
            if not v:
                continue
            if side and outer[0] == U[-v] or not side and outer[-1] == U[v-1]:
                continue
            core,phase = cyclic_label(U,v)
            if side:
                phase = (phase+len(U))%v
            groups.setdefault((1,core),[set(),set()])[side].add((phase,outer))
    return {key:(sorted(a,key=lambda x:(x[0],tuple(reversed(x[1])))),sorted(b))
            for key,(a,b) in groups.items()}


class Cursor:
    def __init__(self,stream):
        self.bits = ''.join(format(b,'08b') for b in stream)
        self.at = 0

    def take(self,k):
        at = self.at
        self.at += k
        assert self.at <= len(self.bits)
        return int(self.bits[at:self.at],2)

    def number(self):
        j = self.bits.index('1',self.at)
        k = j-self.at
        self.at = j
        return self.take(k+1)

    def leaves(self,*widths):
        r = len(widths)
        d = 1
        while d < max(widths):
            d *= 2
        cells = {(0,)*r}
        while d > 1:
            d //= 2
            out = set()
            for base in sorted(cells):
                mask = self.take(2**r)
                for delta in product((0,1),repeat=r):
                    child = int(''.join(map(str,reversed(delta))),2)
                    if (mask // 2**child)%2:
                        out.add(tuple(x+d*t for x,t in zip(base,delta)))
            cells = out
        return cells


def piece(core,i,length):
    return tuple(core[j%len(core)] for j in range(i,i+length))


def stage(cursor,vocab,u,m,prime=None,poly=None,allowed=None):
    target = m+6*u
    answers = {(0,)*target}

    def include(word):
        for j in range(len(word)+1-target):
            answers.add(word[j:j+target])

    pairs = labels(vocab,u,prime,poly,allowed)
    shortcut = allowed is not None
    has_other = any(key[0] and key[1]!=(0,) for key in pairs)
    shorter = cursor.take(1) if shortcut and has_other else False
    for key,(left,right) in sorted(pairs.items()):
        mode,C = key
        if mode == 0:
            if shortcut and min(len(left),len(right))==1:
                relation = product(range(len(left)),range(len(right)))
            else:
                relation = cursor.leaves(len(left),len(right))
            for a,b in relation:
                include(left[a][1]+C+right[b][1])
        else:
            v = len(C)
            active = [[],[]]
            for side,items in enumerate((left,right)):
                for i,flank in items:
                    if shortcut and (C==(0,) or not shorter):
                        long,short = 1,0
                    else:
                        long,short = cursor.take(1),cursor.take(1)
                    if long:
                        if not side:
                            include(flank+piece(C,i,target+v))
                        else:
                            include(piece(C,i-target-v,target+v)+flank)
                    if short:
                        active[side].append((i,flank))
            a,b = active
            if a:
                bound = cursor.number()
                for x,y,q in cursor.leaves(len(a),len(b),bound+1):
                    i,L = a[x]
                    j,R = b[y]
                    r = next(d for d in range(v*q,v*(q+1)) if (i+d)%v == j)
                    include(L+piece(C,i,r)+R)
    return answers


def reconstruct(data,observer=None):
    c = Cursor(data)
    n = c.number()
    w = n.bit_length()
    if n <= 24:
        answer = tuple(c.take(w) for _ in range(n))
    else:
        prime = trial_prime(n)
        seed = [c.take((prime-1).bit_length()) for _ in range(8)]
        vocab = {tuple(c.take(w) for _ in range(24)) for _ in range(c.number())}
        m = 24
        while m < n:
            u = 1 << ((m//24).bit_length()-1)
            vocab = stage(c,vocab,u,m,prime,seed)
            m += 6*u
            if observer:
                observer(m,vocab)
        candidates = {x[j:j+n] for x in vocab for j in range(m-n+1) if 0 not in x[j:j+n]}
        assert len(candidates) == 1
        answer, = candidates
    assert c.bits[c.at:] == '0' * ((-c.at)%8)
    return answer


def plain_choice(n,u,words,seed):
    """Literal public calculation. Intentionally expensive on large signatures."""
    L = (n+1).bit_length()
    width = 1
    while 128*L*width <= u:
        width *= 2
    span = min(u,L)
    turns = 1
    while turns < L*span:
        turns *= 2
    chosen_color,desired = seed[0]%width,seed[1]%turns
    patterns = sorted({w[:4*u] for w in words})
    usable = {x for x in patterns if not period_of(x,u)}
    # Construct the representatives using only set operations.
    needs = {w[:5*u] for w in words}
    lists = []
    blocks = []
    while needs:
        H = min(needs)
        rep = min(y for y in words if y[5*u:10*u]==H)
        needs.difference_update(rep[i:i+5*u] for i in range(len(rep)-5*u+1))
        row = [rep[i:i+4*u] for i in range(len(rep)-4*u+1)]
        lists.extend(tuple(row[i:i+u]) for i in range(len(row)-u+1)
                     if set(row[i:i+u])<=usable)
        if width > 1:
            h = u//2
            blocks.extend(set(row[i:i+h]) for i in range(0,len(row)-h+1,h)
                          if set(row[i:i+h])<=usable)
    colors = {x:0 for x in sorted(usable)}
    C = width
    while C > 1:
        D = 1<<(32*L)
        def value(c,len_):
            x = D
            for _ in range(len_):
                x -= (x+c-1)//c
            return x
        bits = {}
        for x in colors:
            trial = []
            for pick in (0,1):
                bits[x] = pick
                cost = 0
                for block in blocks:
                    if x not in block:
                        continue
                    group = [a for a in block if colors[a]==colors[x]]
                    numbers = [bits[a] for a in group if a in bits]
                    cost += sum(value(C,numbers.count(b)) for b in (0,1))*value(2*C,len(group)-len(numbers))
                trial.append(cost)
            bits[x] = trial.index(min(trial))
        colors = {x:2*c+bits[x] for x,c in colors.items()}
        C //= 2

    def record(line):
        return tuple(x for x in line if colors[x]==colors[line[0]])[:span]

    records = {record(seq) for row in lists for seq in (row,row[::-1])}
    assert all(len(E)==span for E in records)
    weights = {E:1 for E in records}
    for _ in range(desired+1):
        left = set(records)
        won = set()
        while left:
            name = next(x for x in sorted(set().union(*left))
                        if span*sum(weights[E] for E in left if E[0]==x)
                        <= sum(weights[E] for E in left if x in E))
            won.update(E for E in left if E[0]==name)
            left = {E for E in left if name not in E}
        for E in won:
            weights[E] *= 2
    selected = set()
    for U in {w[:8*u] for w in words}:
        pos = 2*u
        x = U[pos:pos+4*u]
        prev = U[pos-1:pos-1+4*u]
        if (x in usable) != (prev in usable):
            selected.add(U)
        elif x in usable and colors[x]==chosen_color:
            for sign in (-1,1):
                row = [U[pos+sign*i:pos+sign*i+4*u] for i in range(u)]
                if set(row)<=usable and record(row) in won:
                    selected.add(U)
    return selected


def literal_base(c,observer=None):
    letter = 0
    known = {(0,)}
    for _ in range(c.number()):
        letter += c.number()
        known.add((letter,))
    for size in range(2,25):
        words = set()
        for middle in sorted({w[:-1] for w in known}):
            a = sorted(w[0] for w in known if w[1:]==middle)
            b = sorted(w[-1] for w in known if w[:-1]==middle)
            if len(a)==1 or len(b)==1:
                edges = product(a,b)
            elif len(a)*len(b) <= 4*(len(a)+len(b)):
                edges = [(x,y) for x in a for y in b if c.take(1)]
            else:
                edges = [(a[x],b[y]) for x,y in c.leaves(len(a),len(b))]
            words.update((x,)+middle+(y,) for x,y in edges)
        known = words
        if observer:
            observer(size,known)
    return known


def reconstruct_public(data,observer=None):
    c = Cursor(data)
    n = c.number()
    w = n.bit_length()
    if n <= 24:
        return reconstruct(data)
    L = (n+1).bit_length()
    u = 1
    while 48*u < n:
        u *= 2
    B = 1
    while 128*L*B <= u:
        B *= 2
    seed = (0 if B==1 else c.take(B.bit_length()-1),c.take((L*L-1).bit_length()))
    vocab = literal_base(c)
    m = 24
    while m < n:
        u = 1 << ((m//24).bit_length()-1)
        selected = plain_choice(n,u,vocab,seed)
        vocab = stage(c,vocab,u,m,allowed=selected)
        m += 6*u
        if observer:
            observer(m,vocab)
    candidates = {x[j:j+n] for x in vocab for j in range(m-n+1) if 0 not in x[j:j+n]}
    assert len(candidates) == 1 and c.bits[c.at:] == '0' * ((-c.at)%8)
    return next(iter(candidates))

