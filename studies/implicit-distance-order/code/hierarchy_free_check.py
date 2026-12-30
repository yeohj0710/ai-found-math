"""Test the compact construction against direct components, with all keys in rank order."""
from itertools import product
from bisect import bisect_left,bisect_right
from collections import Counter
from random import Random

def mark(p,k):
    n=len(p)
    count=[1]*n
    has=[0]*n
    anchors={0}
    for v in range(n-1,0,-1):
        if count[v]>=k or has[v]>=2:
            anchors.add(v)
        if count[v]<k:
            count[p[v]]+=count[v]
        if has[v] or count[v]>=k:
            has[p[v]]+=1
    backbone=[False]*n
    seg=[None]*n
    where=[None]*n
    trunks={}
    for b in sorted(anchors):
        backbone[b]=True
        seg[b]=(b,)
        if not b:continue
        mid=[]
        a=p[b]
        while a not in anchors:
            assert not backbone[a]
            backbone[a]=True
            mid.append(a)
            a=p[a]
        trunks[a,b]=mid[::-1]
        for w in mid:seg[w]=(a,b)
    for v in range(n):
        where[v]=v if backbone[v] else where[p[v]]
    return sorted(anchors),backbone,where,seg,trunks

class Node:
    def __init__(self,l,r,parent=None):
        self.l,self.r=l,r
        self.children=[]
        self.parent=parent
        self.depth=(parent.depth+1 if parent else 1)
        if parent:parent.children.append(self)
    def contains(self,x):return self.l<=x<self.r
    def path(self):
        x=self
        row=[]
        while x:
            row.append(x)
            x=x.parent
        return row[::-1]

def partition(cells,f,comb):
    leaves={}
    def build(l,r,step,parent):
        if r-l==1:
            x=Node(l,r,parent);leaves[l]=x
            return
        while step>=r-l:
            step//=f
        assert step>=1
        x=Node(l,r,parent)
        for t in range(l,r,step):
            if comb and t>l and r-t>step:
                x=Node(t,r,x)
            build(t,min(r,t+step),step//f,x)
    t=1
    while t*f<cells:t*=f
    build(0,cells,t,None)
    return leaves

def test(p,k,f,comb):
    n=len(p)
    marks,back,where,seg,trunks=mark(p,k)
    mid=set(marks)
    cells=2*len(marks)+1
    leaves=partition(cells,f,comb)
    def cell(v):return 2*bisect_left(marks,v)+int(v in mid)
    path={a:leaves[cell(a)].path() for a in marks}
    end={a:path[a][-1] for a in marks}
    # Slow reference: first node missing all adjacent marks.
    ref={}
    for v in range(n):
        if v in mid:ref[v]=end[v];continue
        aa=seg[where[v]]
        ref[v]=next(x for x in leaves[cell(v)].path() if not any(x.contains(cell(a)) for a in aa)
                    or (comb and not x.contains(cell(where[v]))))
    if not comb:
        # Departure from the mark that shares the longest prefix.
        for v in range(n):
            if v in mid:continue
            c=cell(v)
            shared=path[0][0]
            for a in seg[where[v]]:
                row=path[a]
                i,j=0,len(row)-1
                while i+1<j:
                    u=(i+j)//2
                    if row[u].contains(c):i=u
                    else:j=u
                if row[i].depth>shared.depth:shared=row[i]
            ch=shared.children
            end[v]=ch[bisect_right([b.l for b in ch],c)-1]
    else:
        # Merge the sorted trunk keys with the fringe of two marked paths.
        for (a,b),row in trunks.items():
            aa=cell(a);bb=cell(b)
            fringe=[]
            def walk(x):
                if not x.children or not(x.contains(aa) or x.contains(bb)):
                    fringe.append(x);return
                for child in x.children:walk(child)
            walk(path[a][0])
            j=0
            for v in row:
                while fringe[j].r<=cell(v):j+=1
                end[v]=fringe[j]
        limits={}
        for w in range(n):
            if not back[w]:continue
            limits[w]=[]
            for z in end[w].path()[1:]:
                parent=z.parent
                if z is parent.children[0]:
                    limits[w].append(parent.children[1])
            assert all(x.l>y.l for x,y in zip(limits[w],limits[w][1:]))
        for v in range(n):
            if back[v]:continue
            w=where[v]
            row=limits[w];c=cell(v)
            i,j=-1,len(row)
            while i+1<j:
                u=(i+j)//2
                if c>=row[u].l:j=u
                else:i=u
            end[v]=row[j] if j<len(row) else end[w]
    assert end==ref,(p,k,f,comb)
    U={}
    for v,z in end.items():
        assert z.contains(cell(v))
        for y in z.path():U.setdefault(y,set()).add(v)
    hits=0
    for x,A in U.items():
        hits+=1
        prev=-1
        passed=set()
        for y in x.children:
            C=U.get(y,set())
            if C:
                assert min(C)>prev;prev=max(C)
                assert C<=A and not C&passed
                passed.update(C)
        # Only ordered singleton marks may need to stop as bases.
        if not x.children and len(A)==1:continue
        rep={}
        for v in sorted(A):
            rep[v]=rep[p[v]] if p[v] in A else v
        counts=Counter(rep.values())
        for v in A-passed:
            assert counts[rep[v]]<k,(p,k,comb,v,rep,A,passed)
    return hits,sum(map(len,U.values()))

def run():
    rng=Random(331)
    totals=Counter()
    for n in range(2,8):
        for row in product(*(range(i) for i in range(1,n))):
            p=(-1,)+row
            totals['increasing trees']+=1
            for k in range(2,n+1):
                for f,comb in [(2,False),(4,False),(3,True),(5,True)]:
                    a,b=test(p,k,f,comb)
                    totals['constructions']+=1;totals['nonempty nodes']+=a;totals['vertex occurrences']+=b
    for i in range(400):
        n=rng.randrange(14,145)
        p=[-1]+[rng.randrange(max(v-(1 if i%4==0 else 6 if i%4==1 else v),0),v) for v in range(1,n)]
        k=rng.choice([2,3,5,7,11,rng.randrange(2,n+1)])
        f=rng.choice([2,3,4,7,10,16,32,256])
        for comb in (False,True):
            a,b=test(p,k,f,comb)
            totals['larger constructions']+=1;totals['nonempty nodes']+=a;totals['vertex occurrences']+=b
    for a,b in totals.items():print(a,b)
if __name__=='__main__':run()
