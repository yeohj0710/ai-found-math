"""Checks for binary simulation. The theorem does not depend on computation."""
from collections import defaultdict, Counter
from itertools import product
import random


def maxima(rules, reverse=False):
    """Enumerate eligible words via their literal prefixes. All rules can be edited."""
    classes = defaultdict(list)
    for j, rule in enumerate(rules):
        for p in range(len(rule)-1):
            classes[rule[p:p+2]].append((j,p))
    stack = [(2,starts) for starts in classes.values()]
    score, patterns, visited = 0, set(), 0
    while stack:
        l, starts = stack.pop()
        if len(starts) < 2:
            continue
        last, finish, count = None, -1, 0
        for j,p in starts:
            if last != j or p >= finish:
                last, finish = j, p+l
                count += 1
        if count < 2:
            continue
        visited += 1
        val = (l-1)*(count-1)
        if val >= score:
            if val > score:
                score = val
                patterns.clear()
            j,p = starts[0]
            patterns.add(rules[j][p:p+l])
        nxt = defaultdict(list)
        for j,p in starts:
            if p+l < len(rules[j]):
                nxt[rules[j][p+l]].append((j,p))
        stack.extend((l+1, v) for v in nxt.values() if len(v)>1)
    return score, sorted(patterns, reverse=reverse), visited


def reduce_one(word, pat, sym, reverse):
    if reverse:
        return reduce_one(word[::-1],pat[::-1],sym,False)[::-1]
    i = 0
    out = []
    width = len(pat)
    while i < len(word):
        if word[i]==pat[0] and word[i:i+width]==pat:
            out.append(sym)
            i += width
        else:
            out.append(word[i])
            i += 1
    return tuple(out)


def exercise(seed, ms, fs, goal, padding=0, reverse=False, debug=False):
    rng = random.Random(seed)
    X = (0,)+(1,)*ms[0]+(0,)
    targets=[X]+[(0,1)+(0,)*m+(1,0) for m in ms[1:]]
    raw = []
    for i,(target,f) in enumerate(zip(targets,fs)):
        if i:
            raw.append(1)
        connectors = [(),(1,),X if i else (1,1)]
        digits = [k%3 for k in range(f-1)]
        rng.shuffle(digits)
        raw.extend(target)
        for d in digits:
            raw.extend(connectors[d])
            raw.extend(target)
    for t in goal:
        raw.extend(targets[t])
    raw.extend([0]*padding)
    rules=[tuple(raw)]
    labels=[]
    visited=0
    private=0
    while len(labels)<len(targets):
        pat=targets[len(labels)]
        top, words, count=maxima(rules,reverse)
        visited+=count
        if not words:
            raise ValueError("early stop")
        winner=words[0]
        selected=len(rules)+1
        if debug:
            print(len(rules),len(rules[0]),top,len(words),len(winner),winner[:25])
        # Any winner other than the present target must be confined to a
        # completed region, so it may neither contain a zero nor touch a goal pair.
        for w in words:
            if w != pat and (not labels or 0 in w or any(x!=y and x in labels[1:]
                                      and y in labels[1:] for x,y in zip(w,w[1:]))):
                if debug:
                    print("unintended",len(labels),w[:60], "expected",pat[:60])
                return False, (len(raw),len(labels),w[:16],top,count)
        if winner==pat:
            labels.append(selected)
        else:
            private+=1
        rules=[reduce_one(w,winner,selected,reverse) for w in rules]+[winner]
    encoded=tuple(labels[t] for t in goal)
    body=rules[0]
    L=len(body)-len(encoded)-padding
    assert body[L:L+len(encoded)]==encoded
    assert body[L-1]==labels[-1]
    assert body[L+len(encoded):]==(0,)*padding
    pairs=Counter(x for w in rules for x in zip(w,w[1:]))
    assert pairs[body[L-1:L+1]]==1
    if padding:
        assert pairs[(encoded[-1],0)]==1
    internal=Counter(zip(encoded,encoded[1:]))
    assert all(pairs[k]==v for k,v in internal.items())
    return True, (len(raw),len(rules)-1,private,visited)

def children(z,r):
    b,p,q,w=z
    d=w[-1]
    u=w[:-1]
    g=(b+1)*d
    return (0,p,(q+g+b)%(2*r),u),(1,(p+g)%(2*r),q,u)


def letters(r,h):
    for b,p,q in product(range(2),range(2*r),range(2*r)):
        for w in product(range(r),repeat=h):
            yield (b,p,q,w)


def expand(z,r):
    zlist=[z]
    while zlist[0][3]:
        zlist=[child for parent in zlist for child in children(parent,r)]
    return zlist


def level(r,h,F,seed,debug=False):
    rng=random.Random(seed)
    pairs=[]
    for z in letters(r,h):
        b,p,q,w=z
        if p%2==0:
            pairs.append((z,(b,p+1,q,w)))
    rng.shuffle(pairs)
    code={z:i for i,z in enumerate(letters(r,0))}
    text=[]
    for pair in pairs:
        versions=[tuple(code[x] for x in expand(z,r)) for z in pair]
        for i in range(2*F):
            text.extend(versions[i.bit_count()%2])
    # An arbitrary alternating suffix aligned to prescribed pairs.
    intended={tuple(code[x] for x in children(z,r)) for z in letters(r,1)}
    extra=rng.sample(sorted(intended), 7)
    for a,b in (extra+extra[:4]):
        text.extend((a,b))
    text=tuple(text)
    stats=[]
    order=sorted(intended)
    rng.shuffle(order)
    for m in (0,len(order)//2,len(order)-2):
        chosen={pat:len(code)+i for i,pat in enumerate(order[:m])}
        cur=[]
        for i in range(0,len(text),2):
            pat=text[i:i+2]
            assert pat in intended
            if pat in chosen:
                cur.append(chosen[pat])
            else:
                cur.extend(pat)
        score,winners,visited=maxima([tuple(cur)]+order[:m])
        wrong=set(winners)-set(order[m:])
        stats.append((m,score,len(winners),len(wrong),visited))
        if debug and wrong:
            print("wrong",r,h,F,m,list(wrong)[:3])
        assert winners and not wrong
    return len(text),stats


def coordinates(r):
    """Exhaust all pairs of last digits for the theorem radix."""
    checked=0
    for b in (0,1):
        centre=set()
        contact=set()
        for d,e in product(range(r),repeat=2):
            z=(b,0,0,(e,d))
            i,j,k,l=expand(z,r)
            x=(k[1]-j[1])%(2*r),(j[2]-k[2])%(2*r)
            y=(l[1]-i[1])%(2*r),(i[2]-l[2])%(2*r)
            assert x==(((b+1)*d-e)%(2*r),((b+1)*d+b-2*e-1)%(2*r))
            assert y==(((b+1)*d+2*e)%(2*r),((b+1)*d+b+e)%(2*r))
            centre.add(x)
            contact.add(y)
            checked+=1
        assert len(centre)==len(contact)==r*r
    return checked


def inverse_counts(r):
    """Enumerate the maps on all erased digit words with small radices."""
    checked=0
    pair_rules=set()
    totals=Counter()
    for z in letters(r,1):
        c=children(z,r)
        assert c not in pair_rules
        pair_rules.add(c)
        totals.update(c)
    assert set(totals)==set(letters(r,0)) and set(totals.values())=={2*r}
    for h in (2,3,4):
        centre,contact=Counter(),Counter()
        for z in letters(r,h):
            leaves=expand(z,r)
            half=1<<(h-1)
            centre[leaves[half-1],leaves[half]]+=1
            first=leaves[0]
            for shift in (-1,0,1):
                right=(first[0],(first[1]+shift)%(2*r),first[2],first[3])
                contact[leaves[-1],right]+=1
            checked+=1
        assert max(centre.values())<=2*r**(h-2)
        assert max(contact.values())<=6*r**(h-2)
    return checked


def spacing(n):
    """Check the dyadic signatures, without assuming a short prefix is uniform."""
    s=[]
    for i in range(1,n+1):
        v=(i & -i).bit_length()-1
        sig=(i%8192,v%2,(i>>v)%16384)
        code=sig[0]+8192*(sig[1]+2*sig[2])
        mask=i%3**32
        assert ((mask+code)%3**32-mask)%3**32==code
        s.append(code)
    repetitions=0
    for width in (1,2,3,4,5,8,16):
        last={}
        for i in range(n-width+1):
            key=tuple(s[i:i+width])
            if key in last:
                assert i-last[key]>=2048*width
                repetitions+=1
            last[key]=i
    assert repetitions
    return repetitions


def main(extended):
    if not __debug__:
        raise SystemExit("Enable assertions for these checks.")
    r=131 if extended else 128
    print("digit pairs",r,coordinates(r),flush=True)
    tiny=4 if extended else 3
    print("ancestors",tiny,inverse_counts(tiny),flush=True)
    n=131072 if extended else 49152
    print("spacing",n,spacing(n),flush=True)
    levels=[(2,4,2),(3,3,2),(4,3,1)] if extended else [(2,3,2),(3,3,1)]
    for a,h,F in levels:
        length,states=level(a,h,F,30901 if extended else 110)
        print("height tests",(a,h,F),length,states,flush=True)
    # These small examples deliberately shrink the runs and populations.
    # The connectors are balanced and shuffled instead of using asymptotic
    # ternary uniformity. Only the finite claims checked here are intended.
    first=(1,2,3,2,1,2)
    second=(1,2,3,2,3,2,1,2)
    third=(1,2,3,2,3,2,3,2)
    if not extended:
        rows=[(44,(17,15,10,6),(128,170,43,13),first,3,False),
              (8,(18,14,9,5),(1200,150,40,9),second,0,False)]
    else:
        rows=[(123,(23,17,12,7),(1800,132,36,11),second,3,True),
              (404,(21,16,10,6),(516,142,35,11),third,4,False),
              (139,(21,16,10,6),(497,142,35,11),third,4,True)]
    for row in rows:
        ok,stats=exercise(*row)
        assert ok and stats[1]==stats[2]+4
        print("binary steps",row[0],stats,flush=True)
    if extended:
        # Deliberately insufficient separation of the support sizes.
        ok,stats=exercise(92,(25,15,13,6),(800,142,44,12),second)
        assert not ok and stats[:4]==(27886,1,(0,)*13+(1,0),2674)
        print("negative control",stats[0],stats[3],flush=True)
    print("All checks passed.",flush=True)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--extended",action="store_true")
    main(parser.parse_args().extended)
