"""Grouped two-path cover, a joint subdivision, and its RLSLP application.

Uses the actual text occurrences of purchased generators. The witness graph
used for analysis is never an input. The implementation enumerates intervals
and is intended for small exact tests. See reduction.py for the grammar format.
"""

from bisect import bisect_left,bisect_right
from collections import Counter,defaultdict
from dataclasses import dataclass
from math import isqrt

from group_cover import buy
from overlap import prepare
from reduction import Band,Builder,Hierarchy,Limits,height,cost


@dataclass
class Source:
    flip: int
    # Fine-cut INDICES in the oriented layer.
    first: int
    end: int
    # Vertex -> (start index, raw start index, raw start level).
    names: dict

    def interval(self,band):
        f=band.H.rev[band.a] if self.flip else band.fine
        l,r=f.c[self.first],f.c[self.end]
        return (band.H.n-r,band.H.n-l) if self.flip else (l,r)


def enumerate_groups(band,entries):
    """All useful generators, collapsing groups with the same name set."""
    H,lo,hi,c=band.H,band.lo,band.hi,band.lim.c
    unique={}
    for flip in (0,1):
        layers=H.rev if flip else H.layers
        f=layers[band.a]
        keys={(w[::-1] if flip else w):x for x,(side,w) in enumerate(entries) if side==flip}
        widths=sorted({len(w) for w in keys})
        if not keys:
            continue
        for end in range(1,len(f.c)):
            candidates={}
            for k in widths:
                if k>end:
                    break
                key=f.a[end-k:end]
                if key in keys:
                    candidates[end-k]=keys[key]
            if not candidates:
                continue
            earliest=bisect_left(f.c,f.c[end]-3*band.cap)
            for l in range(earliest,max(candidates)+1):
                names={}
                for z,v in candidates.items():
                    if z<l:
                        continue
                    for raw in range(z,max(l,z-c)-1,-1):
                        cut=f.c[raw]
                        dist=min(cut-f.c[l],f.c[end]-cut)
                        for t in range(hi,lo-1,-1):
                            if cut in layers[2*t].ids and (t==hi or dist<=H.scale(t,9)):
                                names[v]=(z,raw,t)
                                break
                        if v in names:
                            break
                if names:
                    idx=frozenset(names)
                    if idx not in unique:
                        unique[idx]=Source(flip,l,end,names)
    return list(unique.values())


class Clipper:
    """All symbols before this band count as single fine letters."""

    def __init__(self,builder,old):
        self.G,self.old=builder,old
        self.len={}
        self.memo={}

    def length(self,v):
        if v is None:
            return 0
        if v<self.old:
            return 1
        if v not in self.len:
            q,k=self.G.rules[v]
            self.len[v]=k*sum(self.length(x) for x in q)
        return self.len[v]

    def trim(self,v,q,flip):
        if not q:
            return v
        if q==self.length(v):
            return None
        assert 0<q<self.length(v) and v>=self.old
        key=(v,q,flip)
        if key in self.memo:
            return self.memo[key]
        row,k=self.G.rules[v]
        if k>1:
            assert self.G.run_length
            u=row[0]
            copies,rem=divmod(q,self.length(u))
            rest=k-copies-int(rem>0)
            partial=self.trim(u,rem,flip) if rem else None
            full=self.G.add((u,),rest,"trim power") if rest>1 else u if rest else None
            out=self.G.cat((full,partial) if flip else (partial,full),"trim")
        else:
            vals=list(row[::-1] if flip else row)
            j=0
            while q>=self.length(vals[j]):
                q-=self.length(vals[j])
                j+=1
            vals=[self.trim(vals[j],q,flip)]+vals[j+1:]
            out=self.G.cat(vals[::-1] if flip else vals,"trim")
        self.memo[key]=out
        return out

    def join(self,items,q,flip):
        seq=[]
        for v in items:
            if q>=self.length(v):
                q-=self.length(v)
            else:
                seq.append(self.trim(v,q,flip))
                q=0
        assert q==0
        return self.G.cat(seq[::-1] if flip else seq,"range")


class Subdivision:
    """Compute every elementary gap between the selected generator cuts."""

    def __init__(self,band,source):
        self.B,self.H,self.G=band,band.H,band.G
        self.source,self.flip=source,source.flip
        self.layers=self.H.rev if self.flip else self.H.layers
        self.f=self.layers[band.a]
        self.U,self.E=self.f.c[source.first],self.f.c[source.end]
        self.k=band.lim.k
        S={self.U,self.E}
        for t in range(band.a,band.b+1):
            layer=self.layers[t]
            i=bisect_left(layer.c,self.U)
            j=bisect_right(layer.c,self.E)-1
            D=self.H.scale(t//2,24*self.k)
            # Include immediate successors and predecessors outside both strips.
            end=bisect_right(layer.c,self.U+D)
            start=bisect_left(layer.c,self.E-D)
            S.update(layer.c[i:min(j+1,end+1)])
            S.update(layer.c[max(i,start-1):j+1])
            if t==band.b:
                S.update(layer.c[i:j+1])
        self.S=tuple(sorted(S))
        self.ids={v:i for i,v in enumerate(self.S)}
        self.extremes={}
        self.straddlers=defaultdict(set)
        self.ranges=0
        self.atoms=[]
        for a,b in zip(self.S,self.S[1:]):
            pieces=[]
            self.emit(band.b,a,b,pieces)
            v=self.cat(pieces,"elementary")
            self.verify(v,a,b)
            self.atoms.append(v)
        self.table={}
        self.blocks={}
        self.divide(0,len(self.atoms))
        self.check_extremes()
        self.G.stats["master_cuts"]+=len(self.S)
        self.G.stats["ranges"]+=self.ranges
        self.G.stats["straddlers"]+=sum(map(len,self.straddlers.values()))

    def cat(self,values,why):
        return self.G.cat(values[::-1] if self.flip else values,why)

    def verify(self,v,a,b):
        n=self.H.n
        l,r=(n-b,n-a) if self.flip else (a,b)
        self.G.verify(v,self.H.T,l,r)

    def emit(self,t,a,b,pieces):
        """An interval inside a single parent, or the initial top layer."""
        if a==b:
            return
        layer=self.layers[t]
        x=bisect_left(layer.c,a)
        y=bisect_right(layer.c,b)-1
        if layer.c[x]!=a:
            assert t>self.B.a
            self.straddlers[t].add(x-1)
            self.emit(t-1,a,min(b,layer.c[x]),pieces)
            if b<=layer.c[x]:
                return
        if x<y:
            names=self.B.named[t]
            self.ranges+=1
            if t==self.B.b:
                pieces.extend(names[u] for u in layer.a[x:y])
            else:
                d=self.layers[t+1]
                ix=bisect_right(d.c,layer.c[x])-1
                l,r=layer.ids[d.c[ix]],layer.ids[d.c[ix+1]]
                v=d.a[ix]
                assert l<=x<y<=r
                if (t+1,v) in self.B.tables:
                    start,end=(r-y,r-x) if self.flip else (x-l,y-l)
                    pieces.append(self.B.tables[t+1,v][start,end])
                    self.G.stats["table_lookups"]+=1
                elif t%2==0:
                    q=y-x
                    if q>1000*self.k:
                        self.extreme(t//2,layer.c[x],layer.c[y],q)
                    pieces.append(self.G.partial(names[layer.a[x]],q))
                else:
                    assert y-x<=self.k
                    pieces.extend(names[u] for u in layer.a[x:y])
        if layer.c[y]!=b:
            assert t>self.B.a
            self.straddlers[t].add(y)
            self.emit(t-1,layer.c[y],b,pieces)

    def extreme(self,j,a,b,q):
        end=int(self.E-b<a-self.U)
        assert min(self.E-b,a-self.U)<=self.H.scale(j,24*self.k+2)
        assert (end,j) not in self.extremes
        assert (b-a)*18*self.H.den[j]>=q*self.H.s[j]
        self.extremes[end,j]=(a,b,q)
        self.G.stats["huge_ranges"]+=1

    def check_extremes(self):
        for end in (0,1):
            seq=sorted(j for e,j in self.extremes if e==end)
            for j,h in zip(seq,seq[1:]):
                a,b,q=self.extremes[end,j]
                assert b-a<=self.H.scale(h,24*self.k+2)
        assert self.ranges<=6*(1+len(self.S)+sum(map(len,self.straddlers.values())))
        for t,ix in self.straddlers.items():
            layer=self.layers[t]
            D=self.H.scale(t//2,24*self.k)
            assert all(layer.c[i]<=self.U+D+1 or layer.c[i+1]>=self.E-D-1 for i in ix)

    def divide(self,x,y):
        """Square-root division for at most three entries per range."""
        if y-x<=4:
            for l in range(x,y):
                v=None
                for r in range(l+1,y+1):
                    v=self.cat((v,self.atoms[r-1]),"ranges")
                    self.table[l,r]=v
            return
        h=isqrt(y-x-1)+1
        self.blocks[x,y]=h
        cuts=list(range(x,y,h))+[y]
        for a,b in zip(cuts,cuts[1:]):
            v=None
            for j in range(a+1,b+1):
                v=self.cat((v,self.atoms[j-1]),"ranges")
                self.table[a,j]=v
            v=None
            for j in range(b-1,a-1,-1):
                v=self.cat((self.atoms[j],v),"ranges")
                self.table[j,b]=v
            self.divide(a,b)
        for i,l in enumerate(cuts[:-1]):
            v=None
            for j in range(i+1,len(cuts)):
                r=cuts[j]
                v=self.cat((v,self.table[cuts[j-1],r]),"ranges")
                self.table[l,r]=v

    def retrieve(self,a,b):
        l,r=self.ids[a],self.ids[b]
        if l==r:
            return ()
        x,y=0,len(self.atoms)
        while (l,r) not in self.table:
            h=self.blocks[x,y]
            p=(l-x)//h
            q=(r-1-x)//h
            if p==q:
                x=x+p*h
                y=min(y,x+h)
            else:
                i=x+(p+1)*h
                j=x+q*h
                return tuple(self.table[u,v] for u,v in ((l,i),(i,j),(j,r)) if u<v)
        return (self.table[l,r],)


class Selected:
    def __init__(self,Q,witness):
        self.Q=Q
        self.z,self.raw,self.level=witness

    def take(self,count):
        if not count:
            return None
        Q=self.Q
        f=Q.f
        a=f.c[self.z]
        end=f.c[self.z+count]
        start=f.c[self.raw]
        assert Q.U<=start<=a<end<=Q.E and start in Q.ids
        if end in Q.ids:
            items=Q.retrieve(start,end)
            v=Q.B.clip.join(items,self.z-self.raw,Q.flip)
            Q.G.stats["range_hits"]+=1
        elif end-a<Q.H.rad[Q.B.lo]:
            # Shorter than every radius of the band. Density leaves at most
            # 63 fine symbols, so write them literally.
            assert count<=63
            names=Q.B.named[Q.B.a]
            v=Q.B.clip.join([names[x] for x in f.a[self.z:self.z+count]],0,Q.flip)
            Q.G.stats["short_start"]+=1
        else:
            # The only other case is the start of a large bridge near a.
            lo=Q.B.lo
            t=Q.B.hi
            while Q.H.rad[t]>end-a:
                t-=1
            assert t>=lo
            # It suffices to find ANY lower level of small density where the
            # end transfers. Search explicitly to audit the locality proof.
            ok=False
            for j in range(t,lo-1,-1):
                layer=Q.layers[2*j]
                if end not in layer.ids or end-a>Q.H.scale(j,9):
                    continue
                for z0 in range(self.raw,self.z+1):
                    if f.c[z0] in layer.ids:
                        m=layer.word(f.c[z0],end)
                        assert len(m)<=Q.B.lim.c+92
                        items=[Q.B.named[2*j][x] for x in m]
                        v=Q.B.clip.join(items,self.z-z0,Q.flip)
                        ok=True
                        Q.G.stats["near_start"]+=1
                        break
                if ok:
                    break
            assert ok,(self.z,self.raw,self.level,a,end,Q.U,Q.E)
        Q.verify(v,a,end)
        return v


class GroupedBand(Band):
    def run(self,expert=None):
        self.clip=Clipper(self.G,len(self.G.rules))
        bodies=self.body_rows()
        if expert is None and len(bodies)==1:
            # One nonempty requirement family with a single row needs one group.
            w,(x,y)=next(iter(bodies.items()))
            selected=[Source(0,x,y,{})]
            uses={(0,w):(0,(x,x,self.lo))}
            matches={w:(len(w),0)}
            self.G.stats["single_body"]+=1
        elif expert is None:
            _,entries,parent,tests=prepare(bodies,self.lim.c)
            groups=enumerate_groups(self,entries)
            result=buy(parent,tests,[set(s.names) for s in groups])
            selected=[groups[j] for j in sorted(result.bought)]
            self.G.stats["available_groups"]+=len(groups)
            self.G.stats["greedy"]+=result.greedy
            self.G.stats["alterations"]+=result.added
            self.G.stats["doublings"]+=result.attempts
            uses={entries[x]:(j,wit) for j,s in enumerate(selected) for x,wit in s.names.items()}
            matches={}
            for w in bodies:
                p=next((m for m in range(len(w),0,-1) if (0,w[:m]) in uses),0)
                q=next((m for m in range(len(w),0,-1) if (1,w[-m:]) in uses),0)
                assert p+q+self.lim.c>=len(w)
                matches[w]=p,q
        else:
            selected,uses,matches=expert(self,bodies)
        self.G.stats["purchases"]+=len(selected)
        self.refs={i:s.interval(self) for i,s in enumerate(selected)}
        self.complete()
        self.cores=[Subdivision(self,s) for s in selected]
        self.edges={k:Selected(self.cores[j],w) for k,(j,w) in uses.items()}
        roots={}
        for v,(x,y,w) in self.rows.items():
            l,r=self.fine.c[x],self.fine.c[y]
            if r-l>self.cap:
                self.G.stats["oversize"]+=1
                roots[v]=self.named[self.b][v]
            elif w is None:
                if v in self.named[self.b]:
                    roots[v]=self.named[self.b][v]
                else:
                    roots[v]=self.G.cat(self.literal(x,y),"literal")
            else:
                roots[v]=self.assemble(x,y,*matches[w])
            self.G.verify(roots[v],self.H.T,l,r)
        return roots


def grouped(H,b,limits=None,run_length=True,expert=None,audit=True):
    limits=limits or Limits.standard(b)
    G=Builder(run_length,audit)
    names={x:-1-x for x in set(H.T)}
    end=height(H.n,b)
    bands=[]
    for i in range(0,end,b):
        band=GroupedBand(H,i,i+b,G,names,limits)
        names=band.run(expert)
        bands.append(band)
    root=G.cat([names[x] for x in H.layers[2*end].a],"start")
    G.verify(root,H.T,0,H.n)
    return G.finish(root),G,bands


def compress(text,run_length=True,audit=True):
    strides=range(2,3+(len(text)-1).bit_length())
    H=Hierarchy(text,max(height(len(text),b) for b in strides))
    sols=[]
    for b in strides:
        out,_,_=grouped(H,b,None,run_length,None,audit)
        sols.append((cost(out),b,out))
    return min(sols)
