"""Exact nonnegativity certificate for three independent offers. Python 3, no imports."""
class Poly(dict):
    # Sparse polynomial ring Z[a,b,c,d].
    def __add__(self, other):
        out = Poly(self)
        for index, value in other.items():
            out[index] = out.get(index, 0) + value
        return out

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({idx: val*other for idx,val in self.items()})
        out = Poly()
        for (i,j,k,l), s in self.items():
            for (m,n,o,p), t in other.items():
                idx = i+m,j+n,k+o,l+p
                out[idx] = out.get(idx,0) + s*t
        return out

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def negative_part(self):
        return Poly({idx: -v for idx,v in self.items() if v < 0})


def cones(a,b,c,d):
    # Columns R, q', w', U. All parameters a,b,c,d are nonnegative.
    yield a, a+b, a+b+c, d
    yield a+b+c, a, a+b+c+d, b
    yield a+b, a, a+b+c, b+d
    yield a+b+c+d, a, a+b, c
    yield a+b+c+d, a, a+b+d, b+c
    # Last two cones subdivide U >= R-q', w' <= R at U-(R-q') = R-w'.
    yield a+b+c+d, a, a+b, b+c+2*d
    yield a+b+c, a, a+b, b+2*c+d


def form(cone,X,J,K):
    R,q,w,U = cone
    Q,W = R+q,R+w
    L = Q+U
    Y,T = X+J,X+J+K
    D = Q*(R*X+q*T)+w*(Q*Y+U*T)
    # G times R Q L W T D, where G is the normalized gap in the proof.
    linear = (R*U+q*Q+w*U)*T+w*Q*Y+R*Q*(X-3*(T+Y))
    return (L*W*linear + 4*R*R*(Q*W*(T-J)+(L*W+Q*Q)*J))*D + 4*R*R*Q*Q*L*(R*X+q*T)*X


def coefficients(cone):
    A = form(cone,1,0,0)
    C = form(cone,0,1,0)
    E = form(cone,0,0,1)
    B = form(cone,1,1,0)-A-C
    D = form(cone,1,0,1)-A-E
    F = form(cone,0,1,1)-C-E
    return A,B,C,D,E,F


def verify(cone):
    A,B,C,D,E,F = coefficients(cone)
    b,d = B.negative_part(),D.negative_part()
    checks = (A,C,E,F,4*A*C-b*b,4*A*E-d*d,4*A*F-2*b*d)
    counts = []
    for i,p in enumerate(checks):
        degree = 6 if i<4 else 12
        for index,value in p.items():
            if value<0 or sum(index)!=degree:
                raise ArithmeticError((i,index,value))
        counts.append(sum(v>0 for v in p.values()))
    return counts


if __name__ == '__main__':
    variables = [Poly({tuple(int(i==j) for i in range(4)):1}) for j in range(4)]
    for i,cone in enumerate(cones(*variables),1):
        print('cone',i,'positive coefficients',*verify(cone))
    print('All seven cones verified with integers.')
