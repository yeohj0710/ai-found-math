"""The binary periods. Only tiny examples should be expanded."""
from itertools import chain


CELL = (0, 1, 2, 3, 2, 1, 3, 0, 1, 3, 0, 2, 3, 2, 0, 1)
BITS = ("01", "001", "0011", "011", "0001", "00011", "00111", "0111")
MARK = "0000100001111"


def level_size(j):
    return 4 << (1 << j)


def choose(k):
    """Return h, p, s without constructing a word. This uses exact integers."""
    assert k >= 2**36
    h, q = 5, 2**16
    while 2*k > 23*q**4:
        h, q = h+1, q*q
    assert 23*q*q <= 2*k
    p = 4*q
    while p <= q*q//16 and 23*p*p < 2*k:
        p *= 2
    if p > q*q//16:
        p = q*q
    s = 2*k//(23*p)
    assert (p == q*q and q <= s <= p) or (4*q <= p <= q*q//16 and p//16 <= s <= p)
    return h, p, s


class Family:
    """Indices in a level place the left role first, then the right role."""

    def __init__(self, h, p, s):
        self.h, self.p, self.s = h, p, s
        self.q = 1 << (1 << (h-1))
        self.r = 2*self.q
        self.m, self.Q, self.L = p*s, 4*p, 1 << h
        self.P = (16*self.m+self.Q)*15*self.L//4+13*(self.Q+1)
        self.pre = 13+self.Q+sum(level_size(j) for j in range(1, h))
        assert p.bit_count() == 1 and 1 <= s <= p
        self.full = p == self.q**2
        codes = list(BITS)
        last = self.p+((p-1) ^ (s-1))
        for j in range(h, 0, -1):
            last = self.children(j, last)[1]
        assert 4 <= last < 8
        codes[last], codes[7] = codes[7], codes[last]
        self.codes = codes

    def top(self, c, tag):
        if self.full:
            return c*(self.r//4) + tag % (self.r//4), tag//(self.r//4)
        i, w = tag % self.r, tag//self.r
        mask = w | (c*(self.p//self.r))
        assert self.p//self.r >= 2 and mask < self.r
        return i, i ^ mask

    def children(self, j, x):
        if j == self.h:
            a, b = self.top(*divmod(x, self.p))
            return a, self.r+b
        e = level_size(j-1)//2
        role, t = divmod(x, level_size(j)//2)
        assert role in (0, 1)
        d = t % 2
        i, k = (t//2) % (e//2), t//e
        return (d*e//2+i, e+(d ^ role)*e//2+k)

    def cell(self, a, b):
        ta = a*2
        if ta >= self.p:
            ta ^= self.p | 3
        tags = (b, b ^ a, b ^ ta, b ^ a ^ ta)
        return tuple(c*self.p+t for c, t in enumerate(tags))

    def cells(self):
        for a in range(self.s):
            for b in range(self.p):
                yield self.cell(a, b)

    def main(self):
        for v in self.cells():
            yield from (v[c] for c in CELL)

    def expand(self, j, x):
        if not j:
            return self.codes[x]
        a, b = self.children(j, x)
        return self.expand(j-1, a)+self.expand(j-1, b)

    def word(self):
        lookup = [self.expand(self.h, x) for x in range(self.Q)]
        training = MARK + MARK.join(lookup) + MARK
        period = training + "".join(lookup[x] for x in self.main())
        assert len(period) == self.P and period.endswith("0111")
        return list(map(int, period))

    def schedule(self):
        """Yield all top symbols in training order, then the main word."""
        return chain(range(self.Q), self.main())
