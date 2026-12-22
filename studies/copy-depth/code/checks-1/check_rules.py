"""Literal, reversed, overlapping and modulo rules on short coded witnesses.
All matches here use direct character comparisons. No text-index package is needed.
"""
from collections import Counter
from check_phase import coded, encode


def instance(k, sigma, m, extra, tail, stats):
    word, tags, q = coded(k, sigma, m, extra)
    whole = len(word)
    word += encode(0, (q - 11) // 4, sigma)[:tail]
    tags += [None] * tail
    n = len(word)
    assert n == whole + tail and tail < q
    M = m + int(extra > 0)
    assert all(word[i:i+4] == [1] * 4 for i in range(0, n-3, q))
    starts = [i for i in range(n-3) if word[i:i+4] == [1] * 4]
    assert starts == list(range(0, n-3, q))
    # Direct comparisons from right to left give every longest forward match.
    lce = [[0] * (n + 1) for _ in range(n + 1)]
    reverse = [[0] * (n + 1) for _ in range(n + 1)]
    for i in range(n-1, -1, -1):
        for j in range(n):
            if word[i] == word[j]:
                lce[i][j] = 1 + lce[i+1][j+1]
                reverse[i][j] = 1 + reverse[i+1][j-1]
                assert reverse[i][j] < 2*q
                stats['reversed_rules'] += reverse[i][j]

    def charge(i, j):
        a, b = tags[i], tags[j]
        if a is None:
            return 0
        if b is not None and a[:2] == b[:2]:
            return abs(a[2] - b[2])
        return M

    for i in range(n):
        for p in range(1, n-i+1):
            length = p + lce[i][i+p]
            stats['max_period_exponent_milli'] = max(
                stats['max_period_exponent_milli'], 1000 * length // p)
            assert length <= 108*p
            if p == 1:
                stats['constant_runs'] += length
            stats['periodic_intervals'] += length - p + 1

        for j in range(n):
            if i == j or not lce[i][j]:
                continue
            d = abs(j-i)
            r = lce[i][j]
            if r >= 2*q:
                assert d % q == 0
                a = list(range(((i+q-1)//q)*q, i+r-q+1, q))
                assert a and all(t < whole for t in a)
                assert len({tags[t][0] for t in a}) == 1
                assert all(tags[t][:2] == tags[t+j-i][:2] for t in a)
                assert len(a) <= 18*(d//q)
            cost = sum(charge(i+t, j+t) for t in range(r))
            assert cost <= 20*q*M
            stats['translations'] += r
            for p in range(1, r+1):
                assert p <= 108*d
                span = p + lce[i][i+p]
                forward = backward = pieces = 0
                prev = -2
                for s in range(span):
                    v = j + (s % p) % d
                    assert word[i+s] == word[v]
                    pieces += (v != prev+1)
                    prev = v
                    forward += charge(i+s, v)
                    backward += charge(v, i+s)
                assert pieces <= 108*108
                assert max(forward, backward) <= 20*q*M*pieces
                # Every prefix from p to span is a legal rule with the same links.
                stats['modulo_rules'] += span - p + 1
                stats['maximal_modulo_rules'] += 1
                if p > d and span > p:
                    stats['double_reductions'] += 1
                if i + span > whole or j + p > whole:
                    stats['tail_matches'] += 1
                stats['most_pieces'] = max(stats['most_pieces'], pieces)
    stats['texts'] += 1


if __name__ == '__main__':
    stats = Counter()
    for k, sigma, m, extra in [(1,2,4,0), (2,2,3,1), (2,5,3,1)]:
        q = coded(k, sigma, m, extra)[2]
        for tail in range(q):
            instance(k, sigma, m, extra, tail, stats)
    assert stats['tail_matches'] and stats['double_reductions']
    print(dict(stats))

