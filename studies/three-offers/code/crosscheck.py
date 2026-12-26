"""Independent route via forward differences of rational original gaps."""
from fractions import Fraction as F
from itertools import product
from math import factorial, comb, prod
from verify import cones, coefficients, Poly

def inverse(i,R,q,w,U):
    # Ordered by the intervals listed in the proof. On each interval
    # these four expressions are nonnegative by its defining inequalities.
    s,t = R-w,w-q
    return [
        (R,q-R,t,U),
        (q,U,R-q-U,w-R),
        (q,R-q,w-R,U-(R-q)),
        (q,t,U,s-U),
        (q,U-s,s,t+s-U),
        (q,t,2*s+t-U,U-(s+t)),
        (q,t,s,U-(2*s+t)),
    ][i]


def check_signs(rows):
    # Direct convolution of all pairs of degree-six coefficients,
    # with no calls to the polynomial class in verify.py.
    sums={}
    for e,(a,b,c,d,g,h) in rows.items():
        if min(a,c,g,h)<0:
            raise ArithmeticError(e)
        for f,(a2,b2,c2,d2,g2,h2) in rows.items():
            index=tuple(i+j for i,j in zip(e,f))
            s=sums.setdefault(index,[0,0,0])
            s[0]+=4*a*c2-min(0,b)*min(0,b2)
            s[1]+=4*a*g2-min(0,d)*min(0,d2)
            s[2]+=4*a*h2-2*min(0,b)*min(0,d2)
    if len(sums)!=455 or min(min(v) for v in sums.values())<0:
        raise ArithmeticError("Degree-twelve check failed")


def sample(params, vec):
    R,q0,w0,U = params
    X,J,K = vec
    T = X+J+K
    Q,L,W = R+q0,R+q0+U,R+w0
    x,y,p,q,w = F(X,T),F(X+J,T),F(U,Q),F(q0,R),F(w0,R)
    r = p+q+w*(y+p)
    a,b = (y+p)/(r+y-q),1/(1+q)
    h,k = (x+q)/(r+x-p),1/(1+p)
    # Expand the expectation over all nine pairs of labels. Outside the
    # active region the weights can be signed, but the identity still holds.
    left=((0,a),(y,b-a),(1+y,1-b))
    right=((0,h),(x,k-h),(1+x,1-k))
    gap=r+x+y+1-4*sum(max(s,t)*u*v for s,u in left for t,v in right)
    D = (r+x-p)*R*Q*T
    value = gap*R*Q*L*W*T*D
    if value.denominator != 1:raise ValueError(value)
    return int(value)


def direct(values):
    a,c,e,b,d,f=[sample(values,v) for v in ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1))]
    return a,b-a-c,c,d-a-e,e,f-c-e


def diff(samples, powers):
    v = [0]*6
    for point in product(*(range(n+1) for n in powers)):
        w = (-1)**(sum(powers)-sum(point))*prod(comb(n,i) for n,i in zip(powers,point))
        for j,r in enumerate(samples[point]):v[j]+=r*w
    den = prod(factorial(n) for n in powers)
    return tuple(F(u,den) for u in v)


def main():
    variables = [Poly({tuple(int(i==j) for i in range(4)):1}) for j in range(4)]
    grid=[p for p in product(range(7),repeat=4) if sum(p)<=6]
    for i,cone in enumerate(cones(*variables)):
        for j in range(4):
            e=tuple(int(k==j) for k in range(4))
            if list(cones(*inverse(i,*e)))[i]!=e:
                raise ArithmeticError("Bad inverse on basis vector")
        result=coefficients(cone)
        table={p:direct(list(cones(*(1+u for u in p)))[i]) for p in grid}
        count=0
        rows={}
        for powers in grid:
            if sum(powers)!=6:continue
            actual=diff(table,powers)
            expected=tuple(c.get(powers,0) for c in result)
            if actual!=expected:raise ValueError((i,powers,actual,expected))
            rows[powers]=tuple(map(int,actual))
            count+=len(expected)
        check_signs(rows)
        print('cone',i+1,'matched',count,'coefficients, inverse and signs passed')
if __name__ == '__main__': main()
