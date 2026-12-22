"""Literal checks of graph schedules, marker decoding, and colour separation."""
from collections import Counter
from itertools import combinations,product
from periodic import build,code,period,require,source,expected


def covers(n,edges):
    for mask in range(1<<n):
        S={v for v in range(1,n+1) if mask>>(v-1)&1}
        if all(S.intersection(e) for e in edges) and all(
            any(S.intersection(e)=={v} for e in edges) for v in S):
            yield S


def graphs(n):
    pairs=list(combinations(range(1,n+1),2))
    for mask in range(1,1<<len(pairs)):
        E=[e for i,e in enumerate(pairs) if mask>>i&1]
        if len({x for e in E for x in e})==n:
            yield E


def distinct_cut(n,E,p,c):
    P=period(n,E,p)
    size=len(source(n,E))
    used={}
    for i,pair in enumerate(zip(P,P[1:]+P[:1])):
        # Verify the boundary pairs separately, including the wrap.
        j=i//size
        if (i+1)%size==0:
            j+=p*p
        require(pair not in used or (j<p*p and used[pair]==j),"pair reused")
        used[pair]=j
        c['cyclic_pairs']+=1
    require((P[-1],P[0]) not in set(zip(P,P[1:])),"period boundary")
    c['periods']+=1


def literal(instance,c,reference=False):
    """One Unicode character per token. str.replace is global and nonoverlapping."""
    z=instance
    a_end,b_end,last=z.stages
    cur=''.join(chr(int(bit)) for bit in z.bits)
    exp={chr(0):'0',chr(1):'1'}
    seen=set(exp.values())
    d=z.d
    for i,(x,y) in enumerate(z.rules,1):
        key=chr(x)+chr(y)
        require(chr(x) in exp and chr(y) in exp and key in cur,"unused rule")
        label=chr(i+1)
        old=cur
        cur=old.replace(key,label)
        val=exp[chr(x)]+exp[chr(y)]
        require(val not in seen,"spelling collision")
        exp[label]=val
        seen.add(val)
        c['replacements']+=len(old)-len(cur)
        if reference:
            temp=[]
            j=0
            while j<len(old):
                if old[j:j+2]==key:
                    temp.append(label)
                    j+=2
                else:
                    temp.append(old[j])
                    j+=1
            require(''.join(temp)==cur,"left-to-right scan mismatch")
            c['literal_rules']+=1
        if i==a_end:
            require(len(cur)==len(z.base)*z.repeat,"alphabet")
            require(all(exp[ch]==code(t,d) for ch,t in zip(cur,z.base*z.repeat)),
                    "letter boundary")
        if i==b_end:
            require(cur==label*z.repeat,"period boundary")
    require(len(cur)==1 and exp[cur]==z.bits,"final token")
    c['rules']+=last
    c['bits']+=len(z.bits)
    c['schedules']+=1


def verify():
    c=Counter()
    for n in range(2,5):
        for E in graphs(n):
            c['graphs']+=1
            for p in (1,3,5,9):
                distinct_cut(n,E,p,c)
            for S in covers(n,E):
                c['covers']+=1
                for p,r in ((1,2),(3,3),(3,5)):
                    I=build(n,E,S,p,r)
                    literal(I,c,reference=(n==2))
    for p in (3,5,9):
        for r in (1,4,7,16):
            literal(build(2,[(1,2)],{1},p,r),c)
    return dict(sorted(c.items()))


def decoding():
    c=Counter()
    for d,size,count in [(1,2,5),(2,4,4),(3,5,3)]:
        L=4*d+8
        a=2*d+3
        book=[code(i,d) for i in range(size)]
        known={}
        for t in product(range(size),repeat=count):
            s=''.join(book[i] for i in t)
            anchors=[a+j*L for j in range(count)]
            require([j for j in range(len(s)) if s.startswith('0000',j)]==anchors,
                    "misplaced marker")
            for left in range(len(s)):
                i=sum(x<left for x in anchors)
                if i+1==count or i==count:
                    break
                for right in range(anchors[i+1]+1,len(s)+1):
                    j=sum(x<right for x in anchors)
                    value=(left%L,t[i:j])
                    key=s[left:right]
                    require(known.setdefault(key,value)==value,"anchor ambiguity")
                    c['windows']+=1
            c['words']+=1
        c['unique']+=len(known)
    return dict(sorted(c.items()))


if __name__=='__main__':
    print('Full merge construction:',verify(),flush=True)
    print('Anchored decoding:',decoding(),flush=True)
    print('All construction checks passed.')

