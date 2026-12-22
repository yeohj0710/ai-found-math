"""Audit the two-parameter lower-bound family without relying on an optimum solver.

These examples test the structural part of the proof. The hard gap choices in
the asymptotic theorem are existential. No claim is made that a tested word
is the most difficult member of its family.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
import json

import sgp
from verify import GrammarGraph

PATTERNS = (b"aaa",b"aab",b"aba",b"abb",b"baa",b"bba")
stats = Counter()


def make_words(gaps, M):
    def build(seq):
        w = b"aaaabb" + b"".join(b"a"*d+b"b" for d in seq)
        assert len(w)+4 <= M
        w += b"a"*(M-len(w))
        assert {w[i:i+3] for i in range(M-2)} == set(PATTERNS)
        assert [i for i in range(M-1) if w[i:i+2] == b"bb"] == [4]
        return w
    return {97:build(gaps),98:build((gaps[0]^1,)+gaps[1:])}


def sequences(words, levels):
    seq = [b"a"]
    for _ in range(levels):
        seq.append(b"".join(words[x] for x in seq[-1]))
    return seq[::-1]


def path_attractor(seq, words, r):
    M = len(words[97])
    R = 64*(r+1)
    slots = [0]*(6*R)
    for parent, child in zip(seq[:0:-1],seq[-2::-1]):
        selected = []
        def take(match, offset):
            i = next(i for i,x in enumerate(slots) if match(x))
            x = slots.pop(i)
            selected.append(M*x+offset)

        for letter in sorted(set(parent)):
            w = words[letter]
            targets = set()
            for i,c in enumerate(w):
                if c == 98:
                    targets.update((i-1,i,i+1))
                elif i == 0 or w[i-1] == 98:
                    targets.add(i+1)
            assert 0 < min(targets) <= max(targets) < M-1
            for j in sorted(targets):
                take(lambda x: parent[x] == letter,j)
        pairs = {parent[i:i+2] for i in range(len(parent)-1)}
        for pair in sorted(pairs):
            take(lambda x: parent[x:x+2] == pair, M-1)
            take(lambda x: parent[x-1:x+1] == pair, 0)
        triples = {parent[i:i+3] for i in range(len(parent)-2)}
        for triple in sorted(triples):
            take(lambda x: parent[x-1:x+2] == triple, 2)
        counts = Counter(child[p-1:p+2] for p in selected)
        assert sum(counts.values()) < R
        stats["assigned_paths"] += len(selected)
        for t in PATTERNS:
            for _ in range(R-counts[t]):
                x = slots.pop()
                selected.append(x*M + words[parent[x]].index(t)+1)
        assert not slots
        assert Counter(child[p-1:p+2] for p in selected) == {w:R for w in PATTERNS}
        slots = selected
    return set(slots)


def suffix_data(t, marked):
    """Check every edge of the compact suffix trie using distances to marked sites."""
    n = len(t)
    order = sgp.suffixes(t)
    rank = [0]*n
    for j,i in enumerate(order):
        rank[i] = j
    lcp = [0]*n
    h = 0
    for i in range(n):
        j = rank[i]
        if j == 0:
            h = 0
            continue
        p = order[j-1]
        while max(p,i)+h < n and t[p+h] == t[i+h]:
            h += 1
        lcp[j] = h
        h = max(0,h-1)
    dist = [n+1]*n
    curr = 2*n
    for i in reversed(range(n)):
        if i in marked:
            curr = i
        dist[i] = curr-i
    # Each stack entry stores depth and children. A leaf also stores distance.
    root = [0,[],n+1]
    stack = [root]
    for pos,h in zip(order,lcp):
        while stack[-1][0] > h:
            stack.pop()
        if stack[-1][0] < h:
            node = [h,[stack[-1][1].pop()],n+1]
            stack[-1][1].append(node)
            stack.append(node)
        stack[-1][1].append([n-pos,[],dist[pos]])
    queue = [root]
    for u in queue:
        queue.extend(u[1])
    lengths = [0]*(n+2)
    for u in reversed(queue):
        for v in u[1]:
            u[2] = min(u[2],v[2])
            if v[0] > u[0]:
                # The shortest factor on the edge has length u.depth+1.
                assert v[2] <= u[0], (u[0], v[0], v[2])
                lengths[u[0]+1] += 1
                lengths[v[0]+1] -= 1
                stats["positive_trie_edges"] += 1
    count = 0
    delta = Fraction(0)
    for i in range(1,n+1):
        count += lengths[i]
        stats["all_distinct_factors"] += count
        delta = max(delta,Fraction(count,i))
        if n <= 200:
            all_words = {t[j:j+i] for j in range(n-i+1)}
            assert count == len(all_words)
            assert all_words == {t[j:j+i] for j in range(n-i+1) if dist[j] < i}
    return order,lcp,delta


def raw_grammar(words,H):
    rules = []
    for layer in range(H):
        for c in ((97,98) if layer < H-1 else (97,)):
            rules.append(tuple(-1-x if layer == 0 else 2*(layer-1)+x-97 for x in words[c]))
    return rules


def project(graph, seq, words):
    """Build tile grammars by projecting an unrelated binary parse graph."""
    root = max(graph.children)
    M = len(words[97])
    total = 0
    p = 1
    for symbols in seq[:-1]:
        limit = p*M
        generated = {}
        cost = 0
        def tokens(i,j):
            return symbols[(i+p-1)//p:j//p]
        for v,(a,b) in graph.children.items():
            if not 3*p <= graph.size[v] <= limit:
                continue
            i = graph.start[v]
            m = i+graph.size[a]
            j = m+graph.size[b]
            left, right = tokens(i,m),tokens(m,j)
            assert len(left)<3 or a in generated
            assert len(right)<3 or b in generated
            ref = tokens(i,j)
            cross = len(ref)-len(left)-len(right)
            assert 0 <= cross <= 1
            if a in generated:
                assert generated[a] == left
            if b in generated:
                assert generated[b] == right
            cost += (1 if a in generated else len(left)) + cross + (1 if b in generated else len(right))
            generated[v] = ref
        pieces = []
        node = root
        remain = limit
        while remain < graph.size[node]:
            a,b = graph.children[node]
            if graph.size[a] >= remain:
                node = a
            else:
                pieces.append(a)
                remain -= graph.size[a]
                node = b
        pieces.append(node)
        start = 0
        output = bytearray()
        covered = 0
        for v in pieces:
            end = start+graph.size[v]
            current = tokens(start,end)
            if current:
                offset = (start+p-1)//p
                output.extend(symbols[len(output):offset])
                if v in generated:
                    assert generated[v] == current
                    output.extend(generated[v])
                    cost += 1
                else:
                    output.extend(current)
                    cost += len(current)
                covered += len(current)
            start = end
        output.extend(symbols[len(output):M])
        assert start == limit and output == words[97]
        cost += M-covered
        total += cost
        p *= M
        stats["projected_prefixes"] += 1
    assert total <= 32 * len(graph.size)
    stats["projection_rhs_symbols"] += total


def example(gaps, M, H, extra=False):
    words = make_words(gaps,M)
    seq = sequences(words,H)
    t = seq[0]
    marks = path_attractor(seq,words,len(gaps))
    sa,lcp,delta = suffix_data(t,marks)
    assert len(gaps) <= 2*len(marks) and delta <= 60
    assert delta == sgp.substring_complexity(t,sa)
    for h in range(1,H):
        p = M**h
        for i,x in enumerate(lcp):
            if x >= 3*p:
                assert (sa[i]-sa[i-1]) % p == 0
                stats["aligned_pairs"] += 1
    for reverse in (False,True):
        project(GrammarGraph(raw_grammar(words,H),t,reverse),seq,words)
    if extra:
        g = sgp.compress(t).rules
        project(GrammarGraph(g,t),seq,words)
    stats["families"] += 1
    return [len(gaps),M,H,len(t),str(delta),len(marks)]


if __name__ == "__main__":
    show = []
    for g in range(4,8):
        show.append(example((g,),64,2,True))
    for g in product(range(4,8),range(16,32)):
        example(g,256,1)
    show.append(example((5,24),256,2,True))
    show.append(example((6,17,95),1024,1,True))
    # Smaller padded blocks stress three successive quota assignments.
    show.append(example((6,),20,3,True))
    show.append(example((4,16),35,3,True))
    print(json.dumps({"checks":dict(stats),"r_M_H_n_delta_sites":show},indent=2))
