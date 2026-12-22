"""Sparse events for marking factors. Indices are zero-based, intervals half-open."""
from itertools import groupby
from heapq import heapify, heappop, heappush
from fractions import Fraction
from collections import defaultdict


class Suffixes:
    def __init__(self, text):
        n = self.n = len(text)
        a = list(text)
        order = list(range(n))
        rows = self.rows = [a]
        size = 1
        while size < n:
            pairs = [(a[i], a[i+size] if i+size < n else -1) for i in range(n)]
            order.sort(key=pairs.__getitem__)
            a = [0]*n
            for i,j in zip(order,order[1:]):
                a[j] = a[i]+(pairs[i]!=pairs[j])
            rows.append(a)
            size *= 2
        rank = self.rank = [0]*n
        self.order = order
        lcp = self.lcp = [0]*n
        for j,p in enumerate(order):
            rank[p] = j
            if j:
                lcp[j] = self.common(order[j-1],p)

    def common(self,i,j):
        s = 0
        for k in range(len(self.rows)-1,-1,-1):
            a = self.rows[k]
            if max(i,j)+s+(1<<k)<=self.n and a[i+s]==a[j+s]:
                s += 1<<k
        return s

    def partition(self,d):
        """An integer name per valid length-d factor. Equal words have equal names."""
        a = [-1]*self.n
        label = 0
        for pos,i in enumerate(self.order):
            label += self.lcp[pos]<d
            if i+d<=self.n:
                a[i] = label
        return a

    def box(self,i,d):
        """Ranks of suffixes starting with text[i:i+d]."""
        assert 1<=d<=self.n-i
        p = self.rank[i]
        lo,hi = -1,p
        while hi>lo+1:
            mid = (hi+lo)//2
            if self.common(i,self.order[mid])>=d:
                hi = mid
            else:
                lo = mid
        first = hi
        lo,hi = p,self.n
        while hi>lo+1:
            mid = (hi+lo)//2
            if self.common(i,self.order[mid])>=d:
                lo = mid
            else:
                hi = mid
        return first,hi

    def requests(self,k,strict=False):
        """Use the shortest required prefix on each compact trie edge."""
        stack = [(0,0)]
        for r in range(self.n+1):
            h = self.lcp[r] if r<self.n else 0
            start = r
            while stack[-1][0]>h:
                end,start = stack.pop()
                base = max(h,stack[-1][0])
                if base<k and (not strict or k<=end):
                    yield self.order[start], k if strict else base+1
            if stack[-1][0]<h:
                stack.append((h,start))
            if r<self.n and self.n-self.order[r]>h:
                stack.append((self.n-self.order[r],r))


def next_mark(n,positions):
    out = [n]*(n+1)
    for j in positions:
        out[j] = j
    for j in range(n-1,-1,-1):
        out[j] = min(out[j],out[j+1])
    return out


def choose_tiles(names,period,u,h,price):
    """Pick whole word types on disjoint tiles of consecutive starts."""
    n = len(price)
    incidence = defaultdict(set)
    tiles = []
    for i in range(0,len(period)-u+1,u):
        if any(period[i:i+u]):
            continue
        row = names[i:i+u]
        assert len(set(row))==u
        for a in row:
            incidence[a].add(len(tiles))
        tiles.append(row)
    partial = [0]
    for w in price:
        partial.append(partial[-1]+w)
    charge = defaultdict(int)
    for j,a in enumerate(names):
        if a in incidence:
            charge[a] += partial[min(n,j+2*h+1)]-partial[max(0,j-2*h)]
    def entry(a):
        m = len(incidence[a])
        return Fraction(charge[a],m),a,m
    heap = [entry(a) for a in incidence]
    heapify(heap)
    chosen = set()
    while heap:
        _,a,m = heappop(heap)
        if len(incidence[a])!=m:
            continue
        chosen.add(a)
        touched = set()
        for i in list(incidence[a]):
            for b in tiles[i]:
                incidence[b].remove(i)
                touched.add(b)
        for b in touched:
            if incidence[b]:
                heappush(heap,entry(b))
    assert not any(incidence.values())
    return [j for j,a in enumerate(names) if a in chosen]


def short_periods(suf,w,u):
    n = suf.n
    labels = suf.partition(w-u)
    near = {}
    out = [0]*(n-w+1)
    for i in range(n-w+u,-1,-1):
        a = labels[i]
        j = near.get(a,n+u+1)
        if i<=n-w and j-i<=u and suf.common(i,j)>=w-(j-i):
            out[i] = j-i
        near[a] = i
    return out


class Scale:
    def __init__(self,suf,h,price):
        n = self.n = suf.n
        self.h = h
        if h<16:
            return
        self.w,self.u = w,u = h//4,h//16
        period = self.period = short_periods(suf,w,u)
        self.swaps = [i for i in range(1,len(period))
                      if bool(period[i-1])!=bool(period[i])]
        self.change = next_mark(n,self.swaps)
        self.marks = choose_tiles(suf.partition(w),period,u,h,price)
        self.first = next_mark(n,self.marks)
        self.runs = []
        self.owner = [None]*len(period)
        j = 0
        while j<len(period):
            v = period[j]
            if not v:
                j+=1
                continue
            a = j
            while j<len(period) and period[j]:
                assert period[j]==v
                j+=1
            zero = min(range(a,a+v),key=suf.rank.__getitem__)
            rec = (a,j+w-1,v,zero)
            self.runs.append(rec)
            self.owner[a:j] = [rec]*(j-a)

    def split(self,start,length):
        assert self.h<=length<2*self.h and start+length<=self.n
        if self.h<16:
            return 'small',(0,)
        last = start+length-self.w
        j = self.change[start+1]
        if j<=last:
            return 'change',(j-start,)
        if not self.period[start]:
            assert self.first[start]<=last
            return 'tile',(self.first[start]-start,)
        _,_,v,zero = self.owner[start]
        a = (zero-start)%v
        b = a+v*((length-1-a)//v)
        return 'period',(a,b)

    def anchors(self,kind):
        h,n = self.h,self.n
        if kind in ('small','tile','change'):
            if kind=='small':
                words = range(n)
            else:
                words = self.marks if kind=='tile' else self.swaps
            for j in words:
                for p in range(max(0,j-2*h),min(n,j+2*h+1)):
                    yield p,j
        elif kind=='period':
            for a,e,v,z in self.runs:
                if e-a<h:
                    continue
                right = z+((e-1-z)//v)*v
                for p in range(a,e):
                    left = z+((p-z)//v)*v
                    for j in sorted({left-v,left,left+v,right,right-v}):
                        if a<=j<e and abs(p-j)<=2*h and (abs(p-j)<=v or e-j<=2*v):
                            yield p,j
        else:
            raise ValueError(kind)


def split_boxes(points,queries,when_hit,n):
    """Disjoint incidence rectangles. An event point is (x,y,d,p); queries are (box,id)."""
    def visit(P,Q,d,a,b):
        if not P or not Q:
            return
        if d==3:
            when_hit(P,Q)
            return
        full,rest = [],[]
        for item in Q:
            l,r = item[0][d]
            if l<=a and b<=r:
                full.append(item)
            elif l<b and a<r:
                rest.append(item)
        if full:
            visit(P,full,d+1,0,n)
        if not rest:
            return
        assert a+1<b
        mid = (a+b)//2
        left,right = [],[]
        for v in P:
            (left if v[d]<mid else right).append(v)
        visit(left,rest,d,a,mid)
        visit(right,rest,d,mid,b)
    visit(points,queries,0,0,n)


def families(suf,rev,requests,price,enabled):
    """One scale, anchor type and orientation per family."""
    grouped = defaultdict(list)
    for rid,(a,m) in enumerate(requests):
        grouped[1<<(m.bit_length()-1)].append((rid,a,m))
    n = suf.n
    for h,things in sorted(grouped.items()):
        z = Scale(suf,h,price)
        tests = defaultdict(list)
        for rid,a,m in things:
            kind,offsets = z.split(a,m)
            for t in offsets:
                j = a+t
                x = rev.box(n-1-j,t+1)
                y = suf.box(j,m-t)
                tests[kind,0].append(((x,y,(0,t+1)),rid))
                tests[kind,1].append(((y,x,(0,m-t)),rid))
        for kind in sorted({k for k,_ in tests}):
            block = [[],[]]
            for p,j in z.anchors(kind):
                if not enabled[p]:
                    continue
                side = int(p>j)
                x,y = rev.rank[n-1-j],suf.rank[j]
                if side:
                    x,y = y,x
                block[side].append((x,y,abs(j-p),p))
            for side in (0,1):
                if block[side]:
                    yield (h,kind,side),block[side],tests[kind,side]
