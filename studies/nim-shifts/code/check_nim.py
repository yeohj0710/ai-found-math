"""Six-pile Moore slow 2-Nim. Integer certificate, Python 3.9+, no packages.
Run with python check_nim.py. A failed check raises an exception even with -O.
"""
from itertools import combinations, product, accumulate
from functools import lru_cache


def require(condition, label):
    if not condition:
        raise ValueError(label)


def children(x, gaps=()):
    # Coordinates are offsets. A gap in the translation dwarfs the offsets.
    for size in (1, 2):
        for chosen in combinations(range(len(x)), size):
            if not all(x[i] > 0 or any(j <= i for j in gaps) for i in chosen):
                continue
            y = tuple(t - (i in chosen) for i, t in enumerate(x))
            if all(i in gaps or y[i-1] <= y[i] for i in range(1, len(x))):
                yield y


@lru_cache(None)
def losing(x):
    return not any(losing(y) for y in children(x))


def five(x):
    a, b, c, d, e = x
    return (a-b) % 2 == (c-d) % 2 == (a+d-e) % 2 == 0


def digits(word):
    return tuple(map(int, word))


seeds = set(map(digits, "111111 111123 111125 111145 111244 111333 112235".split()))


def certify(gaps):
    def options(x):
        return set(children(x, gaps))

    def zero_P(x):
        return x[0] == 0 and five(x[1:])

    # Each listed seed remains P by the shift hypothesis.
    forced_N = set().union(*(options(x) for x in seeds))

    def known_N(y):
        if y[0] == 0:
            return not five(y[1:])
        if y in forced_N or sum(v % 2 for v in y) in (1, 2):
            return True
        return any(zero_P(w) for w in options(y))

    def forced_P(z):
        return all(known_N(y) for y in options(z))

    if 5 in gaps:
        z = digits("011110")
        require(z in options(digits("111111")) and zero_P(z), gaps)
        return "last gap"
    if 3 in gaps:
        z = digits("011023")
        require(z in options(digits("111123")) and zero_P(z), gaps)
        return "middle gap"
    if 1 in gaps:
        a, b = (1, -1, 0, 2, 3, 5), (1, -1, 0, 2, 3, 4)
        for k, z in [(5, a), (4, b)]:
            u = (1, 0, 1, 2, 3, k)
            require(u in forced_N and z in options(u), (gaps, u))
            require(all(known_N(y) for y in options(u) if y != z), (gaps, z))
        require(b in options(a), gaps)
        return "first gap"
    z = digits("110234" if 2 in gaps else "111101")
    require(z in forced_N and forced_P(z), (gaps, z))
    return "second gap" if 2 in gaps else "fourth gap"


def main():
    # Any positive even gap can be represented by 2, any odd gap by 1.
    for g in product(range(3), repeat=5):
        x = tuple(accumulate(g))
        require(five(x) == (not any(five(y) for y in children(x))), x)
    for x in seeds:
        require(losing(x), x)
    count = {}
    for mask in range(1, 32):
        gaps = {i for i in range(1, 6) if mask & (1 << (i-1))}
        label = certify(gaps)
        count[label] = count.get(label, 0) + 1
    print("PASS: 243 gap types, 7 seeds, 31 nonempty sets of rises")
    print(count)


if __name__ == "__main__":
    main()

