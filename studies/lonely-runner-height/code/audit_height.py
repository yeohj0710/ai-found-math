"""Independent finite checks for the height note. Standard library, Python >= 3.10."""
from math import prod, lcm, gcd, isqrt, factorial
from itertools import product,accumulate
from pathlib import Path
from collections import Counter
from fractions import Fraction as R
HERE=Path(__file__).resolve().parent
ROOT=HERE
J=(*range(1,27),28,29,30,34,36,38,40,42,44,46,48)
Q=lcm(*J)
M=8*Q
primes=[q for q in range(2,4097) if all(q%k for k in range(2,isqrt(q)+1))]
def test_rup():
    # Only the permissible implications. Group each guard by its prime.
    pos={frozenset([1032]):'B8'}
    for j in range(1,49):pos[frozenset([j,2*j])]='low'
    for i in range(2,96):
        for j in range(1,97-i):
            c={1024+i,j,1024+i+j}
            if i>j:c.add(1024+i-j)
            c.update(4096+1024*q+i%q for q in primes if j%q==0 and i%q!=0)
            pos[frozenset(c)]='high'
    for j in J:
        for f in (j,1024+j):pos[frozenset([-f,-2*j,-1024-2*j])]='ban'
    db=[None];stats=Counter()
    for line in (ROOT/'ray96half.rup').read_text(encoding='ascii').splitlines():
        z=list(map(int,line.split()))
        if 0 in z:
            k=z.index(0);c=frozenset(z[:k]);h=z[k+1:]
            assert h and all(0<i<len(db) for i in h) and all(-v not in c for v in c)
            untrue=set(c)
            while True:
                out=[db[i]-untrue for i in set(h)]
                if not all(out):break
                fix={next(iter(row)) for row in out if len(row)==1}
                if any(-v in fix for v in fix):break
                extra={-v for v in fix}-untrue
                assert extra
                untrue.update(extra)
            kind='rup'
        else:
            c=frozenset(z)
            if c in pos:kind=pos[c]
            else:
                assert len(c)==2
                (p,r),(q,t)=[divmod(-v-4096,1024)for v in c]
                assert q==p and q in primes and q<=96 and 0<r<q and 0<t<q and r!=t
                kind='mutex'
        db.append(c);stats[kind]+=1
    assert db[-1]==set()
    print('length 96 at x >= c/2',dict(stats))
def classes():
    # local counts from exact valuations, with one forbidden nonzero class at odd q
    D={1:1}
    for q in primes:
        if Q%q:continue
        t=q
        while Q%(q*t)==0:t*=q
        local={1:(t-t//q if q==2 else t-2*t//q)}
        v=q
        while v<=t:
            local[v]=t//v-t//(v*q)
            v*=q
        D={x*y:m*n for x,m in D.items() for y,n in local.items()}
    assert len(D)==5760 and max(D)==Q==776363187600 and sum(D.values())==245248819200
    return D
def pack():
    D=classes()
    lines=(ROOT/'packing.txt').read_text(encoding='ascii').splitlines()
    assert lines[0]=='8 1 100000'
    seed={}
    for raw in lines[1:]:
        g,*z=map(int,raw.split())
        assert g in D and len(z)==7 and g not in seed
        seed[g]=[0]+z
    assert len(seed)==104
    w={}
    # Rebuild only unspecified rows. Locate the known rows for D=g*j.
    # For each of those rows, its contribution changes only at multiples of k.
    for g in sorted(D):
        if g in seed:w[g]=seed[g];continue
        a=[0]+[100000]*7
        for p in primes:
            if p>48:break
            if g%p==0:a=[min(u,v)for u,v in zip(a,w[g//p])]
        for j in J:
            d=g*j
            if d not in D:continue
            delta=[0]*(8*j+1)
            for k in J:
                if k<=j or d%k or k>=8*j:continue
                b=w[d//k]
                for i in range(1,(8*j-1)//k+1):delta[i*k]+=b[i]-b[i-1]
            t=0
            for i in range(j,8*j):
                t+=delta[i]
                if a[i//j]>100000-t:a[i//j]=100000-t
        w[g]=a
    # Check the resulting table from scratch, not via its reconstruction order.
    tight=0
    for d in D:
        assert w[d][0]==0 and all(0<=v<=100000 for v in w[d])
        for p in primes:
            if p>48:break
            if d%p==0:assert all(u<=v for u,v in zip(w[d],w[d//p]))
        steps=[0]*385
        for j in J:
            if d%j:continue
            row=w[d//j]
            for r in range(1,8):
                steps[r*j]+=row[r]; steps[(r+1)*j]-=row[r]
        used=list(accumulate(steps))
        assert used[-1]==0 and max(used)<=100000
        tight+=used.count(100000)
    b=[R(sum(D[d]*w[d][r] for d in D),100000*sum(D.values())) for r in range(8)]+[R(0)]
    B=sum(b)/8; V=sum(abs(y-x)for x,y in zip(b,b[1:]))
    assert B==R(40373844486114757,196199055360000000)
    assert V==R(3728555780665721,6131220480000000)
    assert tight==17094
    print('capacities',len(D)*384,'tight',tight,'integral',B,'variation',V)
    return B,V
def weighted_max(I,xi):
    rows=[]
    for i in (0,1):
        for mask in product((0,1),repeat=5):
            scale=R(1,4) if i==0 else R(3,4)
            w=R(1)
            for p,on in zip((3,5,7,11,13),mask):
                if on:w*=R(p,p-1)
                scale*=R(1 if on else p-1,p)
            rows.append((scale,w/I[i]))
    assert sum(v for v,_ in rows)==1
    def price(z):return sum(v*z*(1 if z<=(1+xi)*a else xi*a/(z-a))for v,a in rows)
    return max((price(z),z) for _,a in rows for z in [(1+xi)*a])
def exp_bounds(x):
    x=R(x);n=200
    assert 0<=x<=125
    t=R(1);s=t
    for i in range(1,n+1):
        t*=x/i;s+=t
    return s,s+t*x/(n+1)/(1-x/(n+2))
def between(n,a,b):
    assert exp_bounds(R(a))[1]<n<exp_bounds(R(b))[0]
def lower_log(n):
    # log(n) = a log(2) + 2 atanh((n-2^a)/(n+2^a)).
    a=n.bit_length()-1;v=1<<a
    z=R(n-v,n+v)
    return a*R(693147,10**6)+2*sum(z**j/j for j in range(1,14,2))
def sieve_checks():
    between(2,'0.693147','0.693148')
    between(500,6,'6.25')
    between(400,'5.99',6)
    between(850,'6.7','6.8')
    between(26,3,'3.26')
    between(28,3,'3.34')
    assert exp_bounds(R('1.84'))[1]<prod(R(q,q-1) for q in primes if q<=29)
    assert exp_bounds(R('5.5'))[0]>29*exp_bounds(R('2.1'))[1]
    assert exp_bounds(1)[1]<R('2.719')
    eta=R(12,10**8)
    # 100 <= L <= 500, splitting the sieve into [31,Z] and (Z,Y]
    Z=2**12;Y=2**24
    small=[q for q in primes if 29<q<=Z]
    assert sum((10**9+q-1)//q for q in small)<850000000
    # Floor at every multiplication, so the test gives a lower bound.
    B=10**12
    for q in small:B=B*(q-1)//q
    assert B>420000000000
    assert sum(int(10**9*lower_log(q)/q) for q in primes)>7*10**9
    assert R('0.693148')+1-R('6.5')/(12*R('0.693148')) < R('0.92')
    r=R('0.85');b=R('0.42');s=R('0.92')
    assert (1-s)*b-r**6/factorial(6)-s*r**5/factorial(5)>R(1,40)
    assert 40*M*(Z**5+Y*Z**4)/eta<exp_bounds(100)[0]
    assert prod(R(q,q-1)for q in primes if q<=400)*exp_bounds(R(500,400)/R('5.99'))[1]<14
    assert R('1.4')-1+R(10,4096)<R('0.5')
    # L>=500. A=0.3+ln(1+4ln L) <3.56 at the left endpoint.
    assert (4*R('3.56')+2)*25<R('0.82')*500
    assert 2*M*exp_bounds(R('3.56'))[1]/eta<exp_bounds(90)[0]
    assert R(2*500*501,500**4*24)<R(14*501,2**24*16)
    print('finite sieve margins PASS')
def compare(B,V):
    for name,L,H,err,I,xi,T in [
        ('two-stage',100,R('0.002009'),R(14*501,2**24*16),('0.198','0.187'),R(1,55),4096)]:
        I=tuple(map(R,I))
        X=(1-H)/96
        assert H<X/4 and H/(8*X)<R(1,16) and 2+H-8*X>R(3,2)
        assert R(2002,1000*25*L*L)<H-R(1,500)
        eta=R(12,10**8)
        assert H-eta>=R(1,500)
        slack=[B-(k*H*V+24*eta+12*R('1.02')*err)/(8*X)-R(1,10**8)-I[i]for i,k in enumerate((R(1,4),1))]
        assert min(slack)>0
        log=R(1,T)+sum(R(1,q*(q-1))for q in primes if 17<=q<=T)
        eps=R(1,10**6)
        assert (1/(1-log)+eps)/(1-eps)<1+xi
        top,z=weighted_max(I,xi)
        actual=top*H/X
        assert (1+eps)*actual<1
        print(name,'remaining margins',*(int(w*10**8)for w in slack),'in 1e-8, z',z,'ratio',actual)
    assert 1000*2*100/(8*X*exp_bounds(50)[0])<R(1,10**8)
    assert 10**6*100**3<exp_bounds(100)[0]*R(1,10**15)
    assert H/(4*3*15015)>R(1,10**9)
    print('arithmetic PASS')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without optimization.')
    test_rup()
    sieve_checks()
    compare(*pack())
