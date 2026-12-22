from itertools import combinations

def pair(m, a, r, s):
    prev, curr = 0, 1
    for k in range(m+1):
        yield curr
        num = ((m-a)*r+a*s-(r+s)*k)*curr+r*s*(m-k+1)*prev
        nxt, rem = divmod(num, k+1)
        assert not rem
        prev, curr = curr, nxt

def example(a=800):
    m = 20*a
    seq = [u+v-w for u,v,w in zip(pair(m,a,1,15), pair(m,3*a,1,3), pair(m,0,1,1))]
    peaks = [k for k in range(1,m) if seq[k-1]<seq[k]>seq[k+1]]
    assert len(peaks)==2
    lo,hi = peaks
    mid = min(range(lo,hi+1), key=seq.__getitem__)
    height = min(seq[lo],seq[hi])
    assert 2*seq[mid] < height
    print('Example peaks', peaks, 'valley',mid,'ratio',seq[mid]/height)
    return seq
from math import comb
def mul(f,g):
    h=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            h[i+j]+=x*y
    return h

def power_product(f,a,b):
    # N=f^a (1+X)^b. E N'=T N.
    e=mul(f,[1,1])
    t=mul([a*j*c for j,c in enumerate(f) if j],[1,1])
    t=[u+b*v for u,v in zip(t,f)]
    buf=[1]
    yield 1
    for k in range(a*(len(f)-1)+b):
        v=sum((t[i]-(k-i)*e[i+1])*buf[-1-i]
              for i in range(min(k+1,len(t))))
        c,rem=divmod(v,k+1)
        assert rem==0
        buf.append(c)
        if len(buf)>len(t): buf.pop(0)
        yield c

def bipartite(a,b,d=3):
    m=2*d*a+b
    f=[comb(d,j)*(2*2**j-1) for j in range(d+1)]
    # P branch, Q branch, and their intersection
    seq=[u+v-w for u,v,w in zip(power_product(f,a,d*a+b),
                              pair(m,d*a+b,1,2),pair(m,d*a,1,2))]
    assert len(seq)==m+1
    assert sum(seq)==(2*3**d-2**d)**a*2**(d*a+b)+3**(d*a+b)*2**(d*a)-3**(d*a)*2**(d*a+b)
    peaks=[k for k in range(1,m) if seq[k-1]<seq[k]>seq[k+1]]
    assert len(peaks)==2
    lo,hi=peaks
    mid=min(range(lo,hi+1),key=seq.__getitem__)
    height=min(seq[lo],seq[hi])
    print('Bipartite',a,b,d,m,peaks,mid,seq[mid]/height)
    return seq,lo,mid,hi

def independence(m,edges):
    masks=[(1<<u)|(1<<v) for u,v in edges]
    h=[0]*(m+1)
    for chosen in range(1<<m):
        if all(chosen & e != e for e in masks):
            h[chosen.bit_count()]+=1
    return h

def corona(h,p):
    m=len(h)-1
    return [sum(h[j]*comb(m-j,k-j)*p**(k-j) for j in range(k+1))
            for k in range(m+1)]

def check_graphs():
    cases=peaks=ratios=0
    for m in range(1,6):
        edges=list(combinations(range(m),2))
        for mask in range(1<<len(edges)):
            graph=[e for i,e in enumerate(edges) if mask>>i&1]
            h=independence(m,graph)
            for p in range(1,5):
                s=corona(h,p)
                for a,b in [(1,10),(1,3),(1,1),(3,2),(10,1)]:
                    cases+=1
                    w=[v*a**k*b**(m-k) for k,v in enumerate(s)]
                    for k in range(1,m):
                        if not w[k-1]<w[k]>w[k+1]: continue
                        peaks+=1
                        u=m-k
                        assert (k+1)*(b+p*a)>m*p*a
                        assert (k-1)*(b+(p+1)*a)<m*(p+1)*a
                        # Jensen bound before the exponential simplification.
                        for d in range(1,k+1):
                            if d*b>p*a*u: break
                            assert w[k-d]*(p*a*(u+d))**d >= w[k]*(p*a*u-b*d)**d
                            ratios+=1
    print('Graph/parameter cases', cases,'strict peaks',peaks,'left comparisons',ratios)

def check_blocks():
    total=0
    for d in (1,2,3):
        for a in (1,2):
            for b in (1,2):
                m=2*d*a+b
                edges=[(g*d+i,a*d+g*d+j) for g in range(a) for i in range(d) for j in range(d)]
                edges.extend((i,2*d*a+j) for i in range(d*a) for j in range(b))
                h=independence(m,edges)
                f=[comb(d,j)*(2*2**j-1) for j in range(d+1)]
                p=[1]
                for _ in range(a): p=mul(p,f)
                direct=mul(p,[comb(d*a+b,k) for k in range(d*a+b+1)])
                assert direct==list(power_product(f,a,d*a+b))
                seq=[u+v-w for u,v,w in zip(direct,pair(m,d*a+b,1,2),pair(m,d*a,1,2))]
                assert seq==corona(h,1)
                total+=1
    print('Direct bipartite block comparisons',total)

def check_bridge():
    # Connected core edge, one filler per side, and two new groups.
    comparisons=0
    for s in (2,3,4):
        m=4+2*s
        edges=[(0,1)]
        for i in range(s):
            edges.extend([(4+i,1),(4+i,3),(4+s+i,0),(4+s+i,2)])
        cross=[(4+i,4+s+j) for i in range(s) for j in range(s)]
        old=None
        for t in range(s*s+1):
            h=independence(m,edges+cross[t:])
            if old is not None:
                gain=[a-b for a,b in zip(h,old)]
                assert gain[2]==1 and min(gain)==0 and not any(gain[2*s+1:])
                for p in (1,2,4):
                    inc=corona(gain,p)
                    for a,b in ((1,100),(1,1),(100,1)):
                        for k in range(1,m+1):
                            if k*(p*a+b)>p*a*(m+1)+2*s*b:
                                assert a*inc[k]<b*inc[k-1]
                                comparisons+=1
            old=h
    print('Strict bridge comparisons',comparisons)

def check_constants():
    from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
    checked=0
    with localcontext() as ctx:
        ctx.prec=110
        ceil=lambda x: int(x.to_integral_value(rounding=ROUND_CEILING))
        nearest=lambda x: int((x+D('.5')).to_integral_value(rounding=ROUND_FLOOR))
        C=2**40
        for p in (1,3,100):
            for x in map(D,('1e-12','0.01','1','100','1e12')):
                r=1/(1+p*x)
                z=x*r
                d=p+ceil(1/x)
                U=1+z
                c=(2-U**(-d)).ln()/(d*U.ln())
                assert D('.4')<c<1
                for R in (1,2,101):
                    for q in (1,2,5):
                        L=2**q
                        A=ceil(C*p*R*L/r)
                        D0=A*r*d*z/U*(c-1/(2*U**d-1))
                        sums=[nearest(c*d*A*(2**i-1)) for i in range(q+1)]
                        E=[D(sums[i+1]-sums[i])-c*d*A*2**i for i in range(q)]
                        errors=[sum((e for i,e in enumerate(E) if j>>i&1),D(0)) for j in range(L)]
                        assert all(abs(u-v)<=D('1.5000000001') for u,v in zip(errors,errors[1:]))
                        for m in (ceil(64*C*R*L*L*p/(r*z)),ceil(256*C*R*L*L*p/(r*z))-1):
                            v=m*p*z*r
                            s=ceil((m*z*r+4).sqrt())
                            f=m-2*s-2*d*A*(L-1)-sums[-1]
                            assert f*2>=m and D0**2/v > 10**6*R
                            assert f*r*z/U-D0>2*s*r+2
                            assert D0+q*r*z<m*r/U
                            assert q*r*z+2<D0/100
                            checked+=1
    print('High precision parameter checks (not proofs)', checked)


def mixed_cliques():
    from itertools import product
    from fractions import Fraction as F
    count=0
    for m in range(1,5):
        edges=list(combinations(range(m),2))
        for mask in range(1<<len(edges)):
            forbidden=[(1<<i)|(1<<j) for k,(i,j) in enumerate(edges) if mask>>k&1]
            independent=[u for u in range(1<<m) if not any(e&u==e for e in forbidden)]
            for private in product((1,2),repeat=m):
                s=[0]*(m+1)
                for u in independent:
                    g=[1]
                    for j,p in enumerate(private):
                        g=mul(g,[0,1] if u>>j&1 else [1,p])
                    s=[a+b for a,b in zip(s,g)]
                low=high=[1]
                for p in private:
                    low=mul(low,[1,p])
                    high=mul(high,[1,p+1])
                for k in range(m):
                    assert s[k+1]*low[k]>=s[k]*low[k+1]
                    assert s[k+1]*high[k]<=s[k]*high[k+1]
                n=m+sum(private)
                for k in range(1,m):
                    assert k*k*s[k]**2<=s[k-1]*((k*k-1)*s[k+1]+n*s[k])
                for x in [F(1,20),F(1),F(15)]:
                    w=[a*x**k for k,a in enumerate(s)]
                    left=sum(p*x/(1+p*x) for p in private)
                    right=sum((p+1)*x/(1+(p+1)*x) for p in private)
                    for k in range(1,m):
                        if w[k-1]<w[k]>w[k+1]:
                            assert left-1<k<right+1
                    count+=1
    print('Variable private sizes, weighted checks',count)


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run Python without -O to keep assertions active.')
    mixed_cliques()
    check_graphs()
    check_blocks()
    check_bridge()
    check_constants()
    example()
    seq,k,b,h=bipartite(1200,1577)
    assert (k,b,h)==(5093,5171,5251)
    height=min(seq[k],seq[h])
    assert 43553*height<100000*seq[b]<43554*height
    print('All checks passed.')

