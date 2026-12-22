"""Optimality certificate for MKT05. Run with Python 3.9+; no solver required."""
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REF = "84f7a72ef609f13d329ac62cdf3da3d09e0c8ef2cf1b746eacf27a4e51223ed8"


def require(ok, error):
    if not ok:
        raise ValueError(error)


def load():
    raw = (HERE / 'MKT05.json').read_bytes()
    require(hashlib.sha256(raw).hexdigest() == REF, 'Instance does not match the published checksum')
    data = json.loads(raw)
    return data['jobs'], [[int(x) for x in row] for row in data['travel']]


def lower(jobs, t):
    home = [row[0] for row in t]
    require(all(t[a][b] >= home[a] - home[b] for a in range(5) for b in range(5)), 'Potential')
    pmin = min(p for job in jobs for op in job for _, p in op)
    tmin = min(x for row in t for x in row if x)
    require((pmin, tmin, max(home)) == (5, 6, 12), 'Time bounds')
    base, discounts = [], [[] for _ in range(5)]
    count = 0
    for j, job in enumerate(jobs, 1):
        options = []
        for path in product(*job):
            cost = last = tail = 0
            for m, p in path:
                if m != last:
                    cost += t[last][m]
                    tail = 0
                last = m
                tail += p
            options.append((cost + home[last], last, tail))
        count += len(options)
        base.append(min(c for c, _, _ in options))
        for c, m, tail in options:
            discounts[m].append((c - base[-1] + tail - home[m], j))
    require(sum(base) == 578 and count == 648, 'Enumeration')
    score = [min(values)[0] for values in discounts[1:]]
    require(score == [-3, -5, -2, 0], 'Last-run scores')
    require([{j for x, j in values if x == min(y for y, _ in values)}
             for values in discounts[1:3]] == [{13}, {8}], 'Mandatory last jobs')
    # See the proof. Nonfinal deliveries include a further trip and operation.
    nonfinal = 2*pmin + tmin - max(home) + pmin - max(home)
    same = 2*min(score) + pmin
    different = sum(sorted(score)[:2])
    one_vehicle = sum(base) + pmin - max(home)
    bound2 = sum(base) + min(same, different, nonfinal)
    require(min(2*one_vehicle, bound2) == 570, 'Lower bound')
    print('Base costs', base, 'sum', sum(base))
    print('Terminal scores', score, 'routes', count, 'lower bound', bound2//2)
    return bound2


def upper(jobs, t, path):
    ops, rides, headers = {}, {}, {}
    for line in path.read_text(encoding='ascii').splitlines():
        parts = line.split('#')[0].split()
        if not parts:
            continue
        kind = parts[0]
        if kind in ('instance', 'makespan'):
            require(len(parts) == 2 and kind not in headers, line)
            headers[kind] = parts[1]
        else:
            require(kind in ('op', 'tr') and len(parts) == (6 if kind == 'op' else 8), line)
            j, i, *row = map(int, parts[1:])
            dest = ops if kind == 'op' else rides
            require((j, i) not in dest, 'Duplicate ' + line)
            dest[j, i] = row
    require(headers.get('instance') == 'MKT05', 'Instance name')
    machines = [[] for _ in range(5)]
    vehicles = [[], [], []]
    finish = 0
    for j, job in enumerate(jobs, 1):
        u = ready = 0
        for i, eligible in enumerate(job, 1):
            m, start, end = ops.pop((j, i))
            require(dict(eligible).get(m) == end - start, ('Processing', j, i))
            if u != m:
                k, a, b, depart, arrive = rides.pop((j, i))
                require(k in (1, 2) and (a, b) == (u, m), ('Trip', j, i))
                require(depart >= ready and arrive == depart + t[a][b], ('Timing', j, i))
                vehicles[k].append((depart, arrive, a, b, j))
                ready = arrive
            require(start >= ready, ('Precedence', j, i))
            machines[m].append((start, end))
            ready, u = end, m
        finish = max(finish, ready)
    require(not ops and not rides, 'Unused records')
    for intervals in machines:
        last = 0
        for start, end in sorted(intervals):
            require(start >= last, 'Machine overlap')
            last = end
    for k in (1, 2):
        pos = last = loaded = empty = 0
        for depart, arrive, a, b, j in sorted(vehicles[k]):
            require(last + t[pos][a] <= depart, ('Vehicle overlap or repositioning', k))
            loaded += arrive - depart
            empty += t[pos][a]
            pos, last = b, arrive
        print('AGV', k, 'trips', len(vehicles[k]), 'loaded', loaded,
              'empty', empty, 'idle', last - loaded - empty, 'last arrival', last)
    require(finish == int(headers['makespan']), 'Claimed makespan')
    print('Operations', sum(map(len, machines)), 'trips', sum(map(len, vehicles)), 'finish', finish)
    return finish


if __name__ == '__main__':
    instance = load()
    twice = lower(*instance)
    end = upper(*instance, Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'MKT05.sol')
    require(twice == 2*end, 'Bounds do not match')
    print('VERIFIED OPTIMUM', end)

