"""Deterministic reference code for the reduction to powers.

This implementation favors inspection over running time. Only small inputs.
Rules are pairs (tuple of children, repetition count). Children take smaller
indices; negative -1-c denotes a terminal. The final handle is explicit.
The unary callback below uses binary doubling, with no extra approximation
claim. The main unconditional construction uses RLSLP rules.
"""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from math import factorial
from random import Random

from overlap import solve


def weight(k):
    return k*factorial(k//4)


def weighted_order(chunks):
    """Exact conditional means for weight k*floor(k/4)! per monotone half."""
    alphabet = dict.fromkeys(x for w in chunks for x in w)
    seen = set()
    events = Counter()
    for w in chunks:
        # An event needs a repetition-free half of length ceil(k/2).
        begin = 0
        longest = 0
        last = {}
        for end,x in enumerate(w):
            begin = max(begin,1+last.get(x,-1))
            last[x] = end
            longest = max(longest,end+1-begin)
        for k in range(3,min(len(w),2*longest)+1):
            h = (k+1)//2
            for j in range(len(w)-k+1):
                q = w[j:j+k]
                if q in seen:
                    continue
                seen.add(q)
                for t in (q[:h],q[-h:][::-1]):
                    if len(set(t))==h:
                        events[t] += weight(k)
    unit = factorial(max(map(len,events),default=1))
    live = {q:v*(unit//factorial(len(q))) for q,v in events.items()}
    expected = sum(live.values())
    ranks = {}
    # A direct scan is slow but makes the derandomization explicit.
    while live:
        change = Counter()
        for q,v in live.items():
            for a in q:
                change[a] -= v
            change[q[0]] += len(q)*v
        x = min(change,key=lambda y:(change[y],y))
        assert change[x] <= 0 and x not in ranks
        ranks[x] = len(ranks)
        reduced = Counter()
        for q,v in live.items():
            if x not in q:
                reduced[q] += v
            elif x==q[0] and len(q)>2:
                reduced[q[1:]] += len(q)*v
        live = reduced
    for x in alphabet:
        if x not in ranks:
            ranks[x] = len(ranks)
    value = sum(v for q,v in events.items()
                if all(ranks[x]<ranks[y] for x,y in zip(q,q[1:])))
    assert unit*value <= expected
    return ranks,value


class Layer:
    def __init__(self,cuts,letters):
        self.c = tuple(cuts)
        self.a = tuple(letters)
        self.ids = {x:i for i,x in enumerate(self.c)}
        assert len(self.c)==len(self.a)+1
        assert len(self.ids)==len(self.c)

    def reverse(self):
        n = self.c[-1]
        return Layer((n-x for x in self.c[::-1]),self.a[::-1])

    def ranges(self):
        return zip(self.c,self.c[1:],self.a)

    def word(self,l,r):
        return self.a[self.ids[l]:self.ids[r]]


def collapse(before,ids):
    alphabet = {}
    spans = {}
    for x,y in zip(ids,ids[1:]):
        word = before.a[x:y]
        if word not in alphabet:
            alphabet[word] = len(alphabet)
            spans[alphabet[word]] = x,y
    after = Layer([before.c[j] for j in ids],
                  [alphabet[before.a[x:y]] for x,y in zip(ids,ids[1:])])
    return after,spans


class Hierarchy:
    """P_j is layer 2*j and I_j is layer 2*j+1."""

    def __init__(self,text,steps,policy="exact",seed=0):
        self.T = tuple(text)
        self.n = len(text)
        assert self.n and min(self.T)>=0
        self.layers = [Layer(range(self.n+1),self.T)]
        self.spans = {}
        self.s = [3**j for j in range(steps+1)]
        self.den = [2**j for j in range(steps+1)]
        self.rad = [0]
        self.order = {}
        self.valley_weight = 0
        rng = Random(seed)
        for j in range(steps):
            u = self.scale(j)
            self.rad.append(self.rad[-1]+3*u)
            a = self.layers[-1]
            indices = [0]
            for t in range(1,len(a.a)):
                if a.a[t-1]!=a.a[t] or a.c[t]-a.c[t-1]>u:
                    indices.append(t)
            indices.append(len(a.a))
            d,self.spans[2*j+1] = collapse(a,indices)
            self.layers.append(d)
            bounds = [0]
            chunks = []
            t = 0
            while t<len(d.a):
                if d.c[t+1]-d.c[t]>u:
                    t += 1
                else:
                    p = t
                    while t<len(d.a) and d.c[t+1]-d.c[t]<=u:
                        t += 1
                    chunks.append(d.a[p:t])
                bounds.append(t)
            if policy=="exact":
                ranks,score = weighted_order(chunks)
            else:
                keys = sorted(set(d.a))
                if policy=="random":
                    rng.shuffle(keys)
                elif policy=="reverse":
                    keys.reverse()
                else:
                    assert policy=="sorted"
                ranks = {x:i for i,x in enumerate(keys)}
            self.order[j] = ranks
            indices = [0]
            for l,r in zip(bounds,bounds[1:]):
                for t in range(l+1,r-1):
                    if ranks[d.a[t-1]]>ranks[d.a[t]]<ranks[d.a[t+1]]:
                        indices.append(t)
                indices.append(r)
            a,self.spans[2*j+2] = collapse(d,indices)
            self.layers.append(a)
            paid = sum(weight(y-x) for x,y in self.spans[2*j+2].values() if y-x>=3)
            self.valley_weight += paid
            if policy=="exact":
                assert paid<=score
        self.rev = [r.reverse() for r in self.layers]

    def scale(self,j,mult=1):
        return (mult*self.s[j])//self.den[j]


class Builder:
    """Acyclic grammar with optional verification by full expansion."""

    def __init__(self,run_length=True,audit=True):
        self.run_length = run_length
        self.rules = []
        self.raw = [] if audit else None
        self.charges = Counter()
        self.stats = Counter()

    def cat(self,values,why="pieces"):
        q = tuple(x for x in values if x is not None)
        if len(q)<2:
            return q[0] if q else None
        return self.add(q,1,why)

    def add(self,q,k,why):
        j = len(self.rules)
        assert q and all(x<j for x in q) and k>=1
        assert k==1 or (len(q)==1 and self.run_length)
        self.rules.append((q,k))
        self.charges[why] += len(q) if k==1 else 2
        if self.raw is not None:
            self.raw.append(tuple(a for i in q for a in self.value(i))*k)
        return j

    def value(self,x):
        return () if x is None else (-1-x,) if x<0 else self.raw[x]

    def verify(self,x,T,l,r):
        if self.raw is not None:
            assert self.value(x)==T[l:r],(l,r,x)

    def partial(self,a,e):
        if not e:
            return None
        if e==1:
            return a
        self.stats["partial_powers"]+=1
        self.stats["partial_bits"]+=e.bit_length()
        cur = a
        for bit in bin(e)[3:]:
            cur = self.cat((cur,cur,a if bit=="1" else None),"clipped powers")
        return cur

    def powers(self,a,exponents):
        if self.run_length:
            return {e:self.add((a,),e,"powers") for e in sorted(exponents)}
        # Unary procedure: all distinct subproblems by halving, memoized.
        built = {1:a}
        def make(e):
            if e not in built:
                h = make(e//2)
                built[e] = self.cat((h,h,a if e%2 else None),"unary")
            return built[e]
        return {e:make(e) for e in sorted(exponents)}

    def finish(self,x):
        # Include the start rule in the ordinary total.
        if x<0 or x!=len(self.rules)-1:
            x = self.add((x,),1,"start")
        live = {x}
        for k in range(x,-1,-1):
            if k in live:
                live.update(a for a in self.rules[k][0] if a>=0)
        out = []
        ids = {}
        for k in sorted(live):
            q,e = self.rules[k]
            ids[k] = len(out)
            out.append((tuple(ids[a] if a>=0 else a for a in q),e))
        return out


@dataclass(frozen=True)
class Limits:
    k: int
    run: int = 1024
    c: int = 512

    @staticmethod
    def standard(b):
        t = 1
        while factorial(t)<(2+b)**6:
            t += 1
        return Limits(max(1024,4*t))


class Band:
    def __init__(self,H,lo,hi,G,fine,limits):
        self.H,self.G = H,G
        self.lo,self.hi = lo,hi
        self.a,self.b = 2*lo,2*hi
        self.lim = limits
        self.fine,self.top = H.layers[self.a],H.layers[self.b]
        self.named = {self.a:fine}
        self.tables = {}
        self.cap = H.scale(hi,limits.k)
        self.refs = {}
        self.edges = {}
        self.unary = {}
        assert limits.k>=max(2,limits.run)
        assert set(self.fine.a)<=fine.keys()

    def body_rows(self):
        """One interval and a trimmed range per distinct short row."""
        self.rows = {}
        bodies = {}
        c = self.lim.c
        for l,r,v in self.top.ranges():
            if v in self.rows:
                continue
            x,y = self.fine.ids[l],self.fine.ids[r]
            if r-l>self.cap or y-x<=3*c:
                self.rows[v] = x,y,None
            else:
                body = self.fine.a[x+c:y-c]
                bodies.setdefault(body,(x+c,y-c))
                self.rows[v] = x,y,body
        return bodies

    def initialize(self,bodies,matches):
        """Record an actual occurrence even when several rows use the name."""
        for w,(x,y) in bodies.items():
            p,q = matches[w]
            assert 0<=p<=len(w) and 0<=q<=len(w) and p+q+self.lim.c>=len(w)
            if p:
                self.refs.setdefault((0,w[:p]),(self.fine.c[x],self.fine.c[x+p]))
            if q:
                self.refs.setdefault((1,w[-q:]),(self.fine.c[y-q],self.fine.c[y]))
        self.G.stats["selected"]+=len(self.refs)
        self.complete()
        for key,(l,r) in self.refs.items():
            self.edges[key] = Ends(self,l,r,key[0])

    def complete(self):
        """Generate all true complete blocks, all high runs and long groups."""
        H,G = self.H,self.G
        need = defaultdict(set)
        for l,r in self.refs.values():
            assert 0<r-l<=3*self.cap
            for t in range(self.a,self.b+1):
                d = H.layers[t]
                i = bisect_left(d.c,l)
                j = bisect_right(d.c,r)-1
                if i<j:
                    need[t].update(d.a[i:j])
        for t in range(self.b,self.a,-1):
            child = H.layers[t-1]
            for v,(x,y) in H.spans[t].items():
                special = y-x>=self.lim.run if t%2 else y-x>self.lim.k
                if special:
                    need[t].add(v)
                if v in need[t]:
                    need[t-1].update(child.a[x:y])
        for t in range(self.a+1,self.b+1):
            child,layer = H.layers[t-1:t+1]
            prev = self.named[t-1]
            now = self.named[t] = {}
            high = defaultdict(dict)
            for v,(x,y) in H.spans[t].items():
                if x+1==y and child.a[x] in prev:
                    now[v] = prev[child.a[x]]
                if v not in need[t]:
                    continue
                q = tuple(prev[w] for w in child.a[x:y])
                if t%2 and len(q)>=self.lim.run:
                    assert len(set(q))==1
                    high[child.a[x]][len(q)] = v
                    continue
                if not t%2 and len(q)>self.lim.k:
                    table = {}
                    for l in range(len(q)):
                        cur = None
                        for r in range(l+1,len(q)+1):
                            cur = G.cat((cur,q[r-1]),"group tables")
                            table[l,r] = cur
                    self.tables[t,v] = table
                    now[v] = table[0,len(q)]
                    G.stats["long_groups"]+=1
                else:
                    now[v] = G.cat(q,"complete")
            for base,exps in high.items():
                G.stats["high_bases"] += 1
                G.stats["high_requests"] += len(exps)
                self.unary[t,base] = set(exps)
                supplied = G.powers(prev[base],exps)
                for e,v in exps.items():
                    now[v] = supplied[e]
            assert need[t]<=now.keys()
            if G.raw is not None:
                for l,r,v in layer.ranges():
                    if v in now:
                        G.verify(now[v],H.T,l,r)

    def literal(self,x,y):
        return (self.named[self.a][z] for z in self.fine.a[x:y])

    def assemble(self,x,y,p,q):
        """An untrimmed short row, with a chosen overlap in its trimmed body."""
        H,G,F,c = self.H,self.G,self.fine,self.lim.c
        L,E = F.c[x+c],F.c[y-c]
        z,w = F.c[x+c+p],F.c[y-c-q]
        P = self.edges[0,F.a[x+c:x+c+p]] if p else None
        S = self.edges[1,F.a[y-c-q:y-c]] if q else None
        d = z-w
        assert d>=0 or F.ids[w]-F.ids[z]<=c
        m1,m2=x+c,y-c
        if d<=0:
            G.stats["gap"]+=1
            middle = [P.take(p) if P else None,*self.literal(F.ids[z],F.ids[w]),S.take(q) if S else None]
        elif d*H.den[self.lo]<24*self.lim.k*H.s[self.lo]:
            G.stats["small_overlap"]+=1
            middle = [P.take(p),S.take(y-c-F.ids[z])]
        else:
            j=self.lo
            while 24*self.lim.k*H.s[j+1]<=d*H.den[j+1]:
                j+=1
            assert j<self.hi
            active = H.layers[2*j]
            pos = bisect_left(active.c,w+(d+2)//3)
            if 3*(active.c[pos]-w)<=2*d:
                k = F.ids[active.c[pos]]
                G.stats["snapped"]+=1
                middle = [P.take(k-x-c),S.take(y-c-k)]
            else:
                a,b = active.c[pos-1],active.c[pos]
                G.stats["bridges"]+=1
                if a<L or b>E:
                    G.stats["outside_trim"]+=1
                bridge = self.named[2*j][active.a[pos-1]]
                m1,m2 = min(x+c,F.ids[a]),max(y-c,F.ids[b])
                assert x<=m1<=m2<=y
                middle = [P.take(max(0,F.ids[a]-x-c)),bridge,S.take(max(0,y-c-F.ids[b]))]
        value = G.cat((*self.literal(x,m1),*middle,*self.literal(m2,y)))
        G.verify(value,H.T,F.c[x],F.c[y])
        return value

    def run(self,force=None):
        bodies = self.body_rows()
        if force is None:
            cover = solve(bodies,self.lim.c)
            matches = cover.lengths
            self.G.stats["doublings"]+=cover.doublings
        else:
            matches = {w:force(w) for w in bodies}
        self.initialize(bodies,matches)
        roots = {}
        for v,(x,y,body) in self.rows.items():
            l,r = self.fine.c[x],self.fine.c[y]
            if r-l>self.cap:
                self.G.stats["oversize"]+=1
                roots[v] = self.named[self.b][v]
            elif body is None and v in self.named[self.b]:
                self.G.stats["available"]+=1
                roots[v] = self.named[self.b][v]
            elif body is None:
                self.G.stats["literal_rows"]+=1
                roots[v] = self.G.cat(self.literal(x,y),"literal")
            else:
                roots[v] = self.assemble(x,y,*matches[body])
            self.G.verify(roots[v],self.H.T,l,r)
        return roots


class Ends:
    """Prefix tables at actual hierarchy cuts, reflected for a suffix."""

    def __init__(self,band,l,r,flip):
        self.band,self.H,self.G,self.flip = band,band.H,band.G,flip
        self.layers = self.H.rev if flip else self.H.layers
        n = self.H.n
        L,E = (n-r,n-l) if flip else (l,r)
        self.L,self.E = L,E
        self.built = {L:None}
        self.first = {}
        self.requests = {}
        a,b = band.a,band.b
        f = self.layers[a]
        self.fine,self.origin = f,f.ids[L]
        self.first[a] = L
        for t in range(a,b+1):
            layer = self.layers[t]
            i = bisect_left(layer.c,L)
            j = bisect_right(layer.c,E)-1
            if i>j:
                self.requests[t] = []
                continue
            left = self.first[t] = layer.c[i]
            if t>a:
                prev = self.first[t-1]
                self.add_range(t-1,prev,left)
            cur = i
            while cur<j and layer.c[cur+1]-L<=self.H.scale(t//2,10):
                self.unit(t,cur)
                cur+=1
            # Predecessors of a real strip. Use ceil(E - D) for integer cuts.
            # If E-D is fractional and the ceiling itself is a cut, include
            # the immediately preceding cut as well.
            q = t//2
            D = self.H.scale(q,24*band.lim.k)
            frac = (24*band.lim.k*self.H.s[q])%self.H.den[q]
            lo = max(i,bisect_right(layer.c,E-D-int(frac>0))-1)
            self.requests[t] = list(range(lo,j+1))
        for t in range(b,a-1,-1):
            layer = self.layers[t]
            positions = self.requests[t]
            if not positions:
                continue
            start = positions[0]
            z = layer.c[start]
            if z not in self.built:
                if t==b:
                    assert z==E and L in layer.ids
                    self.save(z,band.named[t][layer.a[layer.ids[L]]])
                else:
                    parent = self.layers[t+1]
                    k = bisect_right(parent.c,z)-1
                    source = parent.c[k]
                    if source<L:
                        source = self.first[t]
                    assert source in self.built,(source,z,L,E,t)
                    self.add_range(t,source,z)
            for idx in positions[1:]:
                self.unit(t,idx-1)
        assert E in self.built

    def save(self,z,value):
        self.built[z] = value
        L,n = self.L,self.H.n
        l,r = (n-z,n-L) if self.flip else (L,z)
        self.G.verify(value,self.H.T,l,r)

    def cat(self,seq):
        return self.G.cat(seq[::-1] if self.flip else seq,"ends")

    def unit(self,t,i):
        d = self.layers[t]
        if d.c[i+1] in self.built:
            return
        name = self.band.named[t][d.a[i]]
        self.save(d.c[i+1],self.cat((self.built[d.c[i]],name)))

    def add_range(self,t,source,z):
        if z in self.built:
            return
        child,parent = self.layers[t:t+2]
        l,r = child.ids[source],child.ids[z]
        assert l<r
        j = bisect_right(parent.c,source)-1
        assert parent.c[j]<=source<z<=parent.c[j+1]
        v = parent.a[j]
        left = child.ids[parent.c[j]]
        right = child.ids[parent.c[j+1]]
        vals = self.band.named[t]
        if (t+1,v) in self.band.tables:
            a,b = (right-r,right-l) if self.flip else (l-left,r-left)
            name = self.band.tables[t+1,v][a,b]
            self.G.stats["table_lookups"]+=1
        elif not t%2:
            name = self.G.partial(vals[child.a[l]],r-l)
        else:
            assert r-l<=self.band.lim.k
            name = self.cat(tuple(vals[w] for w in child.a[l:r]))
        self.save(z,self.cat((self.built[source],name)))

    def take(self,count):
        z = self.fine.c[self.origin+count]
        assert self.L<=z<=self.E
        return self.built[z]


def height(n,b):
    j = 0
    while 3**j<n*2**j:
        j+=b
    return j


def construct(H,b,limits=None,run_length=True,force=None,audit=True):
    limits = limits or Limits.standard(b)
    G = Builder(run_length,audit)
    names = {x:-1-x for x in set(H.T)}
    end = height(H.n,b)
    assert 2*end<len(H.layers)
    bands = []
    for i in range(0,end,b):
        band = Band(H,i,i+b,G,names,limits)
        names = band.run(force)
        bands.append(band)
    root = G.cat([names[x] for x in H.layers[2*end].a],"start")
    G.verify(root,H.T,0,H.n)
    return G.finish(root),G,bands


def cost(rules):
    return sum(len(q) if e==1 else 2 for q,e in rules)


def best(text,run_length=True,policy="exact",audit=True):
    strides = list(range(2,3+(len(text)-1).bit_length()))
    H = Hierarchy(text,max(height(len(text),b) for b in strides),policy)
    solutions = []
    for b in strides:
        out,_,_ = construct(H,b,None,run_length,None,audit)
        solutions.append((cost(out),b,out))
    return min(solutions)

