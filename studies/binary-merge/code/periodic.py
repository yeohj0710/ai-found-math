"""The binary power construction. Python 3.10+, only the standard library.

Token identifiers 0 and 1 are letters. Rule j (zero based) creates j+2.
Programs operate on actual tokens, including when the output is one token.
"""
from dataclasses import dataclass
from itertools import product


def require(test,info):
    if not test:
        raise RuntimeError(info)


def source(n,edges):
    """Letter 0 is #, letters 1..n are vertices. Others are separators."""
    edges=sorted(edges)
    require(n>=2 and len(edges)==len(set(edges)) and all(1<=u<v<=n
            for u,v in edges) and {x for e in edges for x in e}==set(range(1,n+1)),
            "use a simple graph on 1..n with no isolated vertices")
    pieces=[(0,v) for v in range(1,n+1)]+[(v,0) for v in range(1,n+1)]
    pieces.extend((0,u,0,v,0) for u,v in edges)
    return tuple(x for j,piece in enumerate(pieces,1) for x in piece+(n+j,))


def expected(n,m,c):
    return 6*n+3*m-1+c


def tagged(x,a,b,n,p):
    typ=0 if x==0 else 1 if x<=n else 2
    return p*x+(b+a*typ)%p


def period(n,edges,p):
    require(p>=1 and p%2==1,"positive odd modulus")
    w=source(n,edges)
    return tuple(tagged(x,a,b,n,p) for a,b in product(range(p),repeat=2) for x in w)


def digit(i,d):
    return format(i,'0%db'%d)


def code(i,d):
    z=''.join('1'+bit for bit in digit(i,d))+'1'
    return '00'+z+'0000'+z


@dataclass(frozen=True)
class Instance:
    base: tuple
    bits: str
    rules: tuple
    stages: tuple
    d: int
    p: int
    repeat: int
    cover: tuple


class Builder:
    def __init__(self):
        self.rules=[]
        self.pairs=set()

    def join(self,x,y):
        require((x,y) not in self.pairs,"duplicate ordered pair")
        self.pairs.add((x,y))
        self.rules.append((x,y))
        return len(self.rules)+1

    def glue(self,t):
        it=iter(t)
        x=next(it)
        for y in it:
            x=self.join(x,y)
        return x

    def alphabet(self,Q,d):
        # First distinguish the two markers. The remaining 1-runs start
        # at digit boundaries. Each trie has its own marker token.
        f=self.join(0,0)
        g=self.join(f,f)
        o=self.join(1,1)
        z=self.join(1,0)
        def halves(marker):
            now={'':marker}
            for i in range(1,d+1):
                keys=sorted({digit(a,d)[:i] for a in range(Q)})
                now={x:self.join(now[x[:-1]],o if x[-1]=='1' else z) for x in keys}
            return [self.join(now[digit(a,d)],1) for a in range(Q)]
        left=halves(f)
        right=halves(g)
        return [self.join(x,y) for x,y in zip(left,right)]

    def graph(self,n,edges,S,tok):
        V=range(1,n+1)
        a={v:self.join(tok(0),tok(v)) for v in V if v in S}
        c={v:self.join(a[v],tok(0)) for v in V if v in S}
        b={v:self.join(tok(v),tok(0)) for v in V}
        a.update({v:self.join(tok(0),tok(v)) for v in V if v not in S})
        e=[self.join(a[u],c[v]) if v in S else self.join(c[u],b[v])
           for u,v in sorted(edges)]
        parts=[a[v] for v in V]+[b[v] for v in V]+e
        return self.glue(x for j,t in enumerate(parts,1) for x in (t,tok(n+j)))

    def power(self,one,r):
        levels=[one]
        for j in range(1,r.bit_length()):
            levels.append(self.join(levels[-1],levels[-1]))
        return self.glue(levels[j] for j in reversed(range(r.bit_length())) if (r>>j)&1)


def build(n,edges,cover,p=3,repeat=5):
    """Construct the full schedule using an inclusion-minimal vertex cover."""
    edges=tuple(sorted(edges))
    S=set(cover)
    require(repeat>0 and S<=set(range(1,n+1)),"bad parameters")
    require(all(S.intersection(e) for e in edges),"not a cover")
    require(all(any(S.intersection(e)=={v} for e in edges) for v in S),
            "cover should be inclusion-minimal")
    base=period(n,edges,p)
    Q=max(base)+1
    require(set(base)==set(range(Q)),"unused point")
    d=(Q-1).bit_length()
    book=[code(i,d) for i in range(Q)]
    bits=''.join(book[i] for i in base)*repeat
    maker=Builder()
    tag=maker.alphabet(Q,d)
    a_end=len(maker.rules)
    require(a_end<=4+11*Q,"trie size")
    blocks=[]
    for a,b in product(range(p),repeat=2):
        blocks.append(maker.graph(n,edges,S,lambda v:tag[tagged(v,a,b,n,p)]))
    one=maker.glue(blocks)
    b_end=len(maker.rules)
    require(b_end-a_end==p*p*(expected(n,len(edges),len(S))+1)-1,"block budget")
    maker.power(one,repeat)
    c_end=len(maker.rules)
    require(c_end-b_end==repeat.bit_length()+repeat.bit_count()-2,"power budget")
    return Instance(base,bits,tuple(maker.rules),(a_end,b_end,c_end),d,p,repeat,
                    tuple(sorted(S)))


def scan(seq,pair,ident):
    """One literal left-to-right full merge."""
    out=[]
    i=0
    while i<len(seq):
        if i+1<len(seq) and seq[i]==pair[0] and seq[i+1]==pair[1]:
            out.append(ident)
            i+=2
        else:
            out.append(seq[i])
            i+=1
    return tuple(out)


def greedy(bits,k,overlap=True):
    """Maximise adjacent frequency or the actual replacement count."""
    s=tuple(map(int,bits))
    result=[]
    while len(s)>1 and len(result)<k:
        counts={}
        ends={}
        for i,pair in enumerate(zip(s,s[1:])):
            if overlap or i>=ends.get(pair,0):
                counts[pair]=counts.get(pair,0)+1
                ends[pair]=i+2
        pair=max(counts,key=counts.get)
        result.append(pair)
        s=scan(s,pair,len(result)+1)
    return tuple(result),s


if __name__=='__main__':
    z=build(2,[(1,2)],{1})
    print("Input bits",len(z.bits),"rule totals by stage",z.stages)
    s=tuple(map(int,z.bits))
    for i,pair in enumerate(z.rules,2):
        s=scan(s,pair,i)
    require(len(s)==1,"incomplete schedule")
    print("Final tokens",len(s))

