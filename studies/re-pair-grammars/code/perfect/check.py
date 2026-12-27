"""Small greedy scans for the frequency calculation on four cells."""

from collections import Counter
from itertools import product


def program(word, mode):
    seq = list(word)
    new = max(seq)+1
    births = {}
    steps = 0
    raw_prev = dis_prev = len(seq)
    while True:
        raw = Counter(zip(seq, seq[1:]))
        dis = Counter()
        last = {}
        for i, pair in enumerate(zip(seq, seq[1:])):
            if last.get(pair, -2)+1 < i:
                dis[pair] += 1
                last[pair] = i
        a, b = max(raw.values(), default=0), max(dis.values(), default=0)
        assert a <= raw_prev and b <= dis_prev
        raw_prev, dis_prev = a, b
        scores = raw if mode == 0 or (mode == 2 and steps % 2 == 0) else dis
        top = max(scores.values(), default=0)
        if top < 2:
            break
        selected = min(p for p in scores if scores[p] == top)
        old = len(seq)
        result = []
        i = 0
        while i < len(seq):
            if tuple(seq[i:i+2]) == selected:
                result.append(new)
                i += 2
            else:
                result.append(seq[i])
                i += 1
        count = old-len(result)
        assert dis[selected] == count and a+b <= 4*count
        assert selected not in births
        births[selected] = (new, count, a+b)
        seq = result
        steps += 1
        new += 1
    return births


def local(cells, mode):
    a, b, c, d = cells
    rows = []
    for block, times in [((a, b), 48), ((b, c), 22), ((c, d), 34), (cells, 6)]:
        for _ in range(times):
            rows.extend([10+len(rows), *block])
    edges = program(rows, mode)
    x, _, left = edges[a, b]
    y, _, right = edges[c, d]
    _, _, mid = edges[b, c]
    _, w, _ = edges[x, y]
    assert w == 6 and mid+w <= max(left, right)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    scans = 0
    for mode in range(3):
        for n in range(1, 11):
            for s in product(range(2), repeat=n):
                program(s, mode)
                scans += 1
        for cells in [(0, 1, 2, 3), (0, 1, 1, 2), (0, 0, 1, 2),
                      (0, 1, 2, 2), (0, 0, 1, 1)]:
            local(cells, mode)
    print(f'{scans} binary runs and 15 four-cell inequalities passed.')
