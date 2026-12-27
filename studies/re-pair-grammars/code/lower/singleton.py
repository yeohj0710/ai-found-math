"""Exact left-to-right simulation on the one-letter instance of Lemma 3."""

from collections import Counter
from itertools import product


class Program:
    """A finite concatenation DAG. Node 0 is empty. Negative nodes are tokens."""

    def __init__(self):
        self.rules = [None]
        self.ids = {}

    def join(self, u, v):
        if not u or not v:
            return u or v
        if (u, v) not in self.ids:
            self.ids[u, v] = len(self.rules)
            self.rules.append((u, v))
        return self.ids[u, v]

    def cat(self, seq):
        nodes = list(seq)
        while len(nodes) > 1:
            extra = nodes[-1:] if len(nodes) % 2 else []
            nodes = [self.join(x, y) for x, y in zip(nodes[::2], nodes[1::2])]+extra
        return nodes[0] if nodes else 0

    def power(self, x, k):
        result = 0
        while k:
            if k % 2:
                result = self.join(result, x)
            k //= 2
            if k:
                x = self.join(x, x)
        return result

    def scan(self, root, pair, new):
        # One pending input token is all the state a full greedy scan needs.
        a, b = pair
        out = Program()
        memo = {}

        def visit(i, pending):
            key = (i, pending)
            if key not in memo:
                if i < 0:
                    if pending and i == b:
                        answer = (new, False)
                    else:
                        emitted = a if pending else 0
                        answer = (out.join(emitted, 0 if i == a else i), i == a)
                else:
                    u, v = self.rules[i]
                    left, carry = visit(u, pending)
                    right, carry = visit(v, carry)
                    answer = (out.join(left, right), carry)
                memo[key] = answer
            return memo[key]

        x, carry = visit(root, False)
        return out, out.join(x, a if carry else 0)

    def stats(self, root, lengths):
        # For each node store count, bit length, ends, prefix and suffix runs.
        st = {i: (1, length, i, i, 1, 1) for i, length in lengths.items()}
        for i in range(1, len(self.rules)):
            u, v = self.rules[i]
            n, a, l, x, p, s = st[u]
            m, b, y, r, h, t = st[v]
            st[i] = (n+m, a+b, l, r, p + (h if p == n and x == y else 0),
                     t + (s if t == m and x == y else 0))
        copies = Counter({root: 1})
        raw, disjoint = Counter(), Counter()
        for i in range(len(self.rules)-1, 0, -1):
            k = copies[i]
            if not k:
                continue
            u, v = self.rules[i]
            copies[u] += k
            copies[v] += k
            x, y = st[u][3], st[v][2]
            raw[x, y] += k
            # Joining two equal runs gains one disjoint match iff both are odd.
            if x != y or (st[u][5] % 2 and st[v][4] % 2):
                disjoint[x, y] += k
        return st, raw, disjoint

    def at_cut(self, root, st, pos):
        # Navigate by ORIGINAL bit lengths, even as the number of tokens changes.
        i = root
        while i > 0:
            u, v = self.rules[i]
            if pos == st[u][1]:
                return st[u][3], st[v][2]
            if pos < st[u][1]:
                i = u
            else:
                pos -= st[u][1]
                i = v
        raise AssertionError('an original cut is now inside one token')


def short_checks():
    # Check the streaming transducer against direct lists, with no cut guards.
    for n in range(1, 8):
        for word in product((-1, -2), repeat=n):
            prog = Program()
            root = prog.cat(word)
            st, raw, dis = prog.stats(root, {-1: 1, -2: 1})
            assert st[root][0] == n
            for a, b in product((-1, -2), repeat=2):
                pair = (a, b)
                expect = []
                i = 0
                while i < n:
                    if word[i:i+2] == pair:
                        expect.append(-3)
                        i += 2
                    else:
                        expect.append(word[i])
                        i += 1
                assert raw[pair] == sum(word[j:j+2] == pair for j in range(n-1))
                assert dis[pair] == expect.count(-3)
                q, dst = prog.scan(root, pair, -3)
                table, _, _ = q.stats(dst, {-1: 1, -2: 1, -3: 2})
                assert table[dst][0] == len(expect)
                assert table[dst][1] == n
                assert table[dst][2:4] == (expect[0], expect[-1])
                pos = 0
                for j in range(1, len(expect)):
                    pos += 2 if expect[j-1] == -3 else 1
                    assert q.at_cut(dst, table, pos) == tuple(expect[j-1:j+1])


def example(mode):
    # The last child pair (4,7) defines the spare. The only data label is (0,5).
    codes = ('01', '001', '0011', '011', '0001', '00011', '00111', '0111')
    names = [x+y for x in codes[:4] for y in codes[4:]]
    pairs = [(i, 5+(i+e) % 5) for i in range(5) for e in range(4)]
    assert pairs[-1] == (4, 7)
    B, T = 4096, 2000
    prog = Program()

    def bits(s):
        return prog.cat(-1-int(c) for c in s)

    code = [bits(s) for s in names]
    delimiter = bits('0000100001111')
    rows = [(10+(i+f) % 6, i, j) for i, j in pairs for f in range(6)]
    blocks = [prog.power(prog.cat(code[x] for x in row), T) for row in rows]
    data = prog.cat(code[x] for x in pairs[0])
    suffix = prog.join(prog.cat(blocks), data)
    b = T*sum(len(names[x]) for row in rows for x in row)
    tail = sum(len(names[x]) for x in pairs[0])
    b += tail
    E = 100*(b+1)
    order = list(range(1, 16))+[0]
    prefix = prog.cat(prog.power(prog.join(delimiter, prog.power(code[x], B)), E)
                      for x in order)
    root = prog.join(prefix, suffix)
    length = b+E*sum(13+B*len(s) for s in names)
    lengths = {-1: 1, -2: 1}
    # Record exact short spellings. All longer ones use a single sentinel.
    spelling = {-1: '0', -2: '1'}
    targets = {names[i]+names[j] for i, j in pairs}
    label = names[0]+names[5]
    spare = ''.join(names[x] for x in pairs[-1])
    remaining = targets.copy()
    assert len(remaining) == 20
    step = 0
    finished = None
    while True:
        st, raw, dis = prog.stats(root, lengths)
        assert st[root][1] == length
        frontier = prog.at_cut(root, st, length-b)
        end = prog.at_cut(root, st, length-tail)
        if step >= 24:
            assert raw[frontier] == 1
        if not remaining:
            if finished is None:
                finished = step
                assert tuple(spelling[i] for i in end) == (spare, label)
            assert raw[end] == 1
            assert spelling[st[root][3]] == label
        scores = raw if mode == 'raw' or (mode == 'switch' and step % 2 == 0) else dis
        best = max(scores.values(), default=0)
        if best < 2:
            break
        pair = min(k for k, v in scores.items() if v == best)
        new = -3-step
        lengths[new] = sum(lengths[i] for i in pair)
        s = ''.join(spelling[i] for i in pair) if lengths[new] <= 20 else '*'
        spelling[new] = s
        if step < 8:
            assert s in codes
        elif step < 24:
            assert s in names
        elif s in remaining:
            remaining.remove(s)
        prog, root = prog.scan(root, pair, new)
        step += 1
    assert not remaining and finished is not None
    print(f'One letter ({mode}), B={B}, T={T}, b={b}, E={E}, N={length}, '
          f'checkpoint={finished}, steps={step}, final={st[root][0]}, both cuts intact.')


def threshold():
    # Square the bound in (3) at each end of the allowed range of log2 N.
    for d in range(4, 578):
        assert 4**d < 3**d * (2**74 * d**5)**2
    d = 578
    assert 4**d > 3**d * (2**74 * d**3 * (d+1)**2)**2
    assert 4*d**10 > 3*(d+1)**10
    assert (128*d)**2 == 5473632256
    print('Threshold in (3) checked by integer comparison.')


def check():
    threshold()
    short_checks()
    for mode in ('raw', 'disjoint', 'switch'):
        example(mode)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    check()
