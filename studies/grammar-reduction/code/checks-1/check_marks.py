"""Independent checks on the hidden lists. Does not call the cover solver.

Every band is analyzed in original text coordinates. The input is a graph
known to generate the test text, with no assumption of optimality.
"""
from bisect import bisect_left,bisect_right
from collections import Counter,defaultdict
from random import Random
import json

from check_periods import Graph
from reduction import Hierarchy,height,Limits

stats = Counter()


class Test:
    def __init__(self,g,root,b,mode):
        self.g,self.root,self.b=g,root,b
        self.T=g.raw[root]
        self.size={v:len(a) for v,a in enumerate(g.raw)}
        self.occ=defaultdict(list)
        self.visit(root,0)
        end=height(len(self.T),b)
        self.H=Hierarchy(self.T,end,"random",101+b)
        self.total=0
        for i in range(0,end,b):
            self.k=mode or Limits.standard(b).k
            self.band(i,i+b)
        assert self.total<=130*len(self.occ)
        stats["graphs_and_strides"]+=1
        stats["paid_entries"]+=self.total

    def visit(self,v,start):
        self.occ[v].append(start)
        op=self.g.op[v]
        if op[0]=="t":
            return
        if op[0]=="c":
            a,b=op[1:]
            self.visit(a,start)
            self.visit(b,start+self.size[a])
        else:
            a,k=op[1:]
            w=self.size[a]
            for j in range(k):
                self.visit(a,start+j*w)

    def short(self,w):
        return 16*w*self.H.den[self.lo]<self.H.s[self.lo]

    def band(self,lo,hi):
        H=self.H
        self.lo,self.hi=lo,hi
        self.numer,self.denom=H.s[lo],H.den[lo]
        self.cap=H.scale(hi,self.k)
        self.large={v for v in self.occ if self.size[v]>self.cap}
        self.full={v for v in self.occ if self.size[v]*self.denom>=self.numer and v not in self.large}
        self.forest={}
        self.entries={}
        self.free=set()
        self.fine,self.top=H.layers[2*lo],H.layers[2*hi]
        for v in self.full:
            self.entries["full",v]=(self.occ[v][0],self.size[v])
        for side in (0,1):
            self.forest[side]=self.marks(side)
        self.total+=len(self.entries)
        self.check_site_descent()
        self.sources=defaultdict(set)
        self.offsets=defaultdict(set)
        self.pivot_words=defaultdict(set)
        self.allrows=0
        self.fixed=0
        for l,r,_ in self.top.ranges():
            if r-l<=self.cap:
                self.row(l,r)
        for entry,S in self.offsets.items():
            assert len(S)<=250*(self.b+self.k)
            # Re-evaluate every possible offset in the fixed occurrence.
            start,length=self.entries[entry]
            for x in S:
                u=hi
                while H.rad[u]>min(x,length-x):
                    u-=1
                assert u>=lo and start+x in H.layers[2*u].ids
                if u<hi:
                    assert min(x,length-x)<=H.scale(u,9)
                stats["offsets"]+=1
        for (entry,pivot,side),words in self.pivot_words.items():
            assert len(words)<=len(self.offsets[entry])+2
        stats["word_pivots"]+=len(self.pivot_words)
        stats["bands"]+=1

    def marks(self,side):
        graph={}
        dist={}
        for v in sorted(self.large):
            op=self.g.op[v]
            if op[0]=="c":
                a,b=op[1:] if not side else op[1:][::-1]
                if a in self.large:
                    graph[v]=(a,0)
                elif b in self.large:
                    graph[v]=(b,self.size[a])
            else:
                assert op[0]=="p"
                a,k=op[1:]
                if a in self.large:
                    graph[v]=(a,0)
                elif self.short(self.size[a]):
                    self.free.add(v)
            dist[v]=dist[graph[v][0]]+graph[v][1] if v in graph else 0
        marked=self.large-graph.keys()
        used=set()
        for v in sorted(self.large,key=lambda v:-dist[v]):
            path=[v]
            cur=v
            while cur not in marked:
                nex,w=graph[cur]
                if (dist[v]-dist[nex])*self.denom>=self.numer:
                    break
                path.append(nex)
                cur=nex
            if cur in marked:
                continue
            assert not used.intersection(path)
            assert sum(min(self.numer,graph[x][1]*self.denom) for x in path)>=self.numer
            used.update(path)
            marked.add(cur)
            stats["charged_paths"]+=1
        for v in marked:
            if v in self.free:
                continue
            op=self.g.op[v]
            length=self.cap
            if op[0]=="p" and v not in graph:
                w=self.size[op[1]]
                length=min(self.size[v],((self.cap+w-1)//w+1)*w)
                assert not self.short(w) and length<=3*self.cap
                stats["power_windows"]+=1
            start=self.occ[v][0]+(self.size[v]-length if side else 0)
            self.entries[side,v]=start,length
        result={}
        for v in self.large:
            cur=v
            while cur not in marked:
                cur=graph[cur][0]
            result[v]=cur,dist[v]-dist[cur]
            assert result[v][1]*self.denom<self.numer
        return result

    def check_site_descent(self):
        """Collect only seams and short gaps, then check each interior label."""
        for t in range(2*self.lo,2*self.hi+1):
            layer=self.H.layers[t]
            j=t//2
            rad=self.H.rad[j]+(self.H.scale(j) if t%2 else 0)
            core=set()
            sites=set()
            for (kind,v),(start,m) in self.entries.items():
                end=start+m
                op=self.g.op[v]
                locations={start,end}
                if op[0]=="c":
                    a,b=op[1:]
                    cut=self.occ[v][0]+self.size[a]
                    if start<=cut<=end:
                        locations.add(cut)
                    if kind!="full" and v in self.large:
                        x,y=(a,b) if not kind else (b,a)
                        if x in self.large or y in self.large:
                            child=x if x in self.large else y
                            sibling=0 if child==x else self.size[x]
                            u,skip=self.forest[kind][child]
                            offset=sibling+skip
                            if offset<=m:
                                locations.add(start+offset if not kind else end-offset)
                elif op[0]=="p":
                    a=op[1]
                    if a not in self.large:
                        if self.short(self.size[a]):
                            assert bisect_left(self.fine.c,end)-bisect_right(self.fine.c,start)+1<=100
                            locations.update((start,end))
                        else:
                            locations.add(start+self.size[a])
                    elif kind!="full":
                        u,skip=self.forest[kind][a]
                        if skip<=m:
                            locations.add(start+skip if not kind else end-skip)
                # Record representatives intersecting a designated site, its
                # small gap, or an uncharged tiny-period power.
                left=bisect_left(layer.c,start+rad)
                right=bisect_right(layer.c,end-rad)-1
                if right<=left:
                    continue
                core.update(layer.a[left:right])
                for p in locations:
                    a=max(left,bisect_left(layer.c,p-rad-self.H.scale(self.lo)-1)-1)
                    b=min(right,bisect_right(layer.c,p+rad+self.H.scale(self.lo)+1))
                    sites.update(layer.a[a:b])
                if op[0]=="p" and self.short(self.size[op[1]]):
                    sites.update(layer.a[left:right])
                if kind!="full":
                    children=op[1:] if op[0]=="c" else op[1:2]
                    for child in children:
                        if child in self.large and self.forest[kind][child][0] in self.free:
                            assert right-left<=300 or op[0]=="c"
                            cut=self.occ[v][0]+(self.size[op[1]] if kind and op[0]=="c" else 0)
                            if op[0]=="c" and not kind and child==op[2]:
                                cut=self.occ[v][0]+self.size[op[1]]
                            if op[0]=="c" and kind and child==op[1]:
                                cut=self.occ[v][0]
                            lo=max(left,bisect_left(layer.c,cut))
                            hi=min(right,bisect_right(layer.c,cut+self.size[child])-1)
                            if hi>lo:
                                assert hi-lo<=180
                                sites.update(layer.a[lo:hi])
            assert core<=sites,(t,core-sites)
            stats["core_labels"]+=len(core)

    def side(self,v,start,direction,l,r):
        """Return an actual containing word aligned at the seam of a row."""
        if v in self.large:
            u,skip=self.forest[direction][v]
            if u in self.free or skip>=r-l:
                return []
            entry=(direction,u)
            width=self.entries[entry][1]
            origin=start+skip if not direction else start+self.size[v]-skip-width
        elif v in self.full:
            entry=("full",v)
            origin=start
            width=self.size[v]
        else:
            return []
        return [(entry,origin,max(l,origin),min(r,origin+width),width if direction else 0,direction)]

    def lowest(self,l,r):
        v,start=self.root,0
        while True:
            op=self.g.op[v]
            if op[0]=="t":
                return []
            if op[0]=="c":
                a,b=op[1:]
                cut=start+self.size[a]
                if r<=cut:
                    v=a
                    continue
                if l>=cut:
                    v,start=b,cut
                    continue
                if v in self.large:
                    return self.side(a,start,1,l,cut)+self.side(b,cut,0,cut,r)
                if v not in self.full:
                    return []
                entry=("full",v)
                return [(entry,start,l,cut,cut-start,1),(entry,start,cut,r,cut-start,0)]
            a,k=op[1:]
            w=self.size[a]
            first,last=(l-start)//w,(r-1-start)//w
            if first==last:
                v,start=a,start+first*w
                continue
            if a in self.large:
                assert last==first+1
                cut=start+last*w
                return self.side(a,cut-w,1,l,cut)+self.side(a,cut,0,cut,r)
            if self.short(w) or (v not in self.large and v not in self.full):
                stats["free_power"]+=1
                return []
            entry=(0,v) if v in self.large else ("full",v)
            width=self.entries[entry][1]
            t=width//w
            shift=min(first,k-t)
            origin=start+shift*w
            assert origin<=l<r<=origin+width
            x,y=first-shift,last-shift
            if x<120 or y>=t-120:
                pivot= x+1 if x<120 else y
                c=origin+pivot*w
                assert l<c<r and min(pivot,t-pivot)<=120
                return [(entry,origin,l,c,c-origin,1),(entry,origin,c,r,c-origin,0)]
            assert 16*w*self.H.den[self.hi]>=self.H.s[self.hi]
            cp = self.entries[entry][0]
            left,right=cp+l-origin,cp+r-origin
            assert self.top.ids[left]+1==self.top.ids[right]
            stats["deep_copy"]+=1
            return [(entry,origin,l,r,r-origin,1)]

    def row(self,l,r):
        parts=self.lowest(l,r)
        i=self.lo
        F=self.fine
        left,right=F.ids[l],F.ids[r]
        count=0
        intervals=[]
        for entry,origin,x,y,pivot,side in parts:
            fixed,m=self.entries[entry]
            assert self.T[origin:origin+m]==self.T[fixed:fixed+m]
            assert origin<=x<y<=origin+m
            margin=self.H.rad[i]
            a=bisect_left(F.c,max(x,origin+margin))
            b=bisect_right(F.c,min(y,origin+m-margin))-1
            if a>=b:
                continue
            rel=F.c[a]-origin if side else F.c[b]-origin
            if side and F.c[a]==l or not side and F.c[b]==r:
                self.offsets[entry].add(rel)
            ax,bx=F.c[a]+fixed-origin,F.c[b]+fixed-origin
            assert F.word(ax,bx)==F.a[a:b]
            if side:
                assert bx==F.c[bisect_right(F.c,fixed+min(m-margin,pivot))-1]
            else:
                assert ax==F.c[bisect_left(F.c,fixed+max(margin,pivot))]
            self.pivot_words[entry,pivot,side].add(F.a[a:b])
            count+=b-a
            intervals.append((a,b))
        loss=right-left-count
        assert 0<=loss<=512,(l,r,loss,parts)
        assert len(intervals)<=2
        # Also check the algebra of trimming with every useful small budget.
        for c in range(loss,min(loss+3,(right-left-1)//3+1)):
            p,q=left+c,right-c
            edges=[(max(p,x),min(q,y)) for x,y in intervals if max(p,x)<min(q,y)]
            assert edges and len(edges)<=2
            assert p==edges[0][0] or q==edges[-1][1]
            if len(edges)==2:
                assert p==edges[0][0] and q==edges[1][1]
            assert q-p-sum(y-x for x,y in edges)<=c
            stats["trimmed"]+=1
        stats["short_rows"]+=1
        stats["maximum_loss"]=max(stats["maximum_loss"],loss)


def main():
    rng=Random(59031)
    for k in range(28):
        g=Graph()
        v=g.letter(3)
        for i in range(rng.randrange(3,11)):
            t=bytes(rng.randrange(3) for _ in range(rng.randrange(1,18)))
            a=g.spelling(t,rng.choice((0,1,-1)))
            if i%2==0:
                a=g.rep(a,rng.randrange(2,24))
            v=g.cat(a,v) if rng.getrandbits(1) else g.cat(v,a)
        if k%4==0:
            v=g.rep(v,4)
        for b in (2,4,8):
            Test(g,v,b,rng.choice((0,3,8)))
    for side in (-1,1):
        g=Graph()
        v=g.spelling(bytes(rng.randrange(5) for _ in range(330)),side)
        for b in (2,3):
            Test(g,v,b,3)
    for w in (bytes([0]),b"acb",bytes(range(17))):
        g=Graph()
        v=g.rep(g.spelling(w),360)
        Test(g,v,2,0)
        Test(g,v,3,6)
    for s in ("paid_entries","charged_paths","core_labels","trimmed","power_windows","free_power","deep_copy"):
        assert stats[s]>0,s
    print(json.dumps(dict(sorted(stats.items())),indent=2))


if __name__=="__main__":
    main()
