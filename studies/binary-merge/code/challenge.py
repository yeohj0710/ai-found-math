"""Adversarial clipping and projection tests, deterministic with fixed seed.

These tests do not solve SAT or test an asymptotic hardness assumption.
"""
from collections import Counter
from random import Random
from math import isqrt
from periodic import require


def verify(u,r,mode,rng,c):
    d=len(u)
    word=u*r
    # Each item contains its spelling and interval. A chosen pair is applied
    # to some or all of its occurrences. Use one derivation per spelling.
    cur=[(x,i,i+1) for i,x in enumerate(word)]
    rules={}
    records=[]
    while len(cur)>1:
        available=Counter()
        for a,b in zip(cur,cur[1:]):
            x,y=a[0],b[0]
            if x+y not in rules or rules[x+y]==(x,y):
                available[x,y]+=1
        if not available:
            break
        pairs=sorted(available)
        if mode==0:
            pair=max(available,key=available.get)
        elif mode==1:
            pair=max(pairs,key=lambda e: (u[-1]+u[0] in ''.join(e),available[e]))
        else:
            pair=rng.choice(pairs)
        x,y=pair
        rules[x+y]=pair
        i=0
        after=[]
        need=True
        while i<len(cur):
            if (i+1<len(cur) and (cur[i][0],cur[i+1][0])==pair
                    and (need or mode!=3 or rng.randrange(2))):
                a,m=cur[i][1:]
                b=cur[i+1][2]
                records.append((a,m,b,x+y))
                after.append((x+y,a,b))
                i+=2
                need=False
            else:
                after.append(cur[i])
                i+=1
        cur=after
        if mode==3 and len(cur)<r and rng.randrange(4)==0:
            break
    c['forests']+=1
    c['nodes']+=len(records)
    c['multi_period']+=sum((b-1)//d-a//d>=2 for a,m,b,_ in records)
    masks={}
    active=set()
    for a,m,b,Z in records:
        if b-a<2:
            raise RuntimeError("rule size")
        left=sum(1 for _ in range((-a)%d,m-a,d))
        right=sum(1 for _ in range((-m)%d,b-m,d))
        if left+right>=2:
            require(masks.setdefault(Z,(a%d,left,right))==(a%d,left,right),"phase")
        if left and right:
            active.add(Z)
    counts={1}
    for Z in rules:
        if Z in active:
            _,x,y=masks[Z]
            require(x in counts and y in counts,"operand not ready")
            counts.add(x+y)
    totals=[sum(j%d==0 for j in range(a,b)) for _,a,b in cur]
    require(sum(totals)==r and all(t==0 or t in counts for t in totals),"root counts")
    c['active']+=len(active)
    for start in range(0,len(word),d):
        stop=start+d
        used={}
        for a,m,b,Z in records:
            if start<m<stop:
                clipped=(word[max(a,start):m],word[m:min(b,stop)])
                if Z in used:
                    require(start<=a and b<=stop,"clipping collision")
                    c['reused']+=1
                require(used.setdefault(Z,clipped)==clipped,"inconsistent clipped rule")
        c['periods']+=1
        if stop<len(word) and any(a<=start and b>stop for _,a,b in cur):
            # The root spans consecutive marked positions.
            idx=next(z for a,m,b,z in records if m==stop)
            require(idx not in used and len((set(used)|{idx})&active)==1,"active split")
            require(len(rules)-len(active)>=len(used),"count budget")
            c['windows']+=1


def tests():
    rng=Random(90238)
    c=Counter()
    for n in range(2,15):
        for u in ('0'+'1'*n+'0','0'+'1101'*n+'0','0'*n+'1'*n,
                  '0'+'1'*n+'001'*n+'2','0'+'101'*n+'0',
                  '0'+'1011'*n+'0','0'+'110111'*n+'0'):
            require(u[-1]+u[0] not in u,"boundary")
            for r in (2,3,7,13):
                for mode in range(4):
                    verify(u,r,mode,rng,c)
    require(c['reused'] and c['windows'] and c['multi_period'],"coverage")
    return dict(sorted(c.items()))


def budgets():
    """Check (15)-(16) with integer arithmetic on illustrative size parameters."""
    counter=Counter()
    # A numerical example of constant choices. No claim on the PCP constants.
    delta_den=32
    p=65537
    for logm in (12,18,27,40,60):
        m=1<<logm
        for e in (3*m,5*m,12*m):
            v=3*m
            q=3*v+e+1
            t=p*p
            Q=p*q
            D=4*(Q-1).bit_length()+8
            f=(6*v+6*e)*t*D
            C=4+11*Q
            B=t*(6*v+3*e+2*m)-1
            gap=t*m//delta_den
            target=B+gap//2
            require(8*C<=gap,"alphabet cost")
            # Square-root budget with exact lengths.
            r=(target*target+f-1)//f
            n=r*f
            k=isqrt(n)
            extra=r.bit_count()+r.bit_length()-2
            require(B+C+extra<=k and k+k//100000<=B+3*gap//4,"sqrt margins")
            counter['sqrt']+=1
            # For k=floor(log n)^2 let J=ceil(sqrt(target)).
            # The multiple f*ceil(2^J/f) has floor-log J as f<2^J.
            J=isqrt(target-1)+1
            k=J*J
            require(f.bit_length()<=J and B+C+2*(J+1)<=k
                    and k+k//100000<=B+3*gap//4,"log-squared margins")
            counter['log_squared']+=1
    return dict(sorted(counter.items()))


if __name__=='__main__':
    print('Projection:',tests())
    print('Illustrative budget checks:',budgets())
    print('All additional checks passed.')

