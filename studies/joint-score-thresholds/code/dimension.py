"""Sharpness, fixed forecasts for the leader and integer reporting grids."""
from solver import F, matrix, analyze, differences, lcm, save, OUT
from examples import realize, vertices

def check_limits():
    examined = 0
    for d in (2, 3, 4):
        for k in range(2, 5):
            for r in (F(1, 3), F(3, 4)):
                delta = r / (1 - r)
                row = [F(1)] + [-(d*delta + 1)/(d-1)]*(d-1)
                mats = [[row[:] for _ in range(k)]]
                if k == d:
                    mats.append([[F(1) if i != j else -(d*delta + d-1)
                                  for j in range(d)] for i in range(k)])
                for a in mats:
                    _, s = realize(a)
                    leader, results = analyze(s)
                    assert leader == 0
                    for ids, x in results.items():
                        want = None if len(ids) == k == d and a != mats[0] else r
                        assert x['t'] == want
                        examined += 1
    return examined

def grid(d):
    """Test a finite list using only integer multiples of 1/(2d).
    Use counts to avoid expanding large rational constructions into rows."""
    k, m = 2, 2*d
    delta = F(1, 2)
    hvals = [F(1), F(1,4), F(0), F(-1,4)]
    gains = [F(2*j+1, 2*m) for j in range(d)]
    mats = [[[((2*h - 1) if i == j else F(1)) if j < k
              else -(d*delta + k*h)/(d-k) for j in range(d)]
             for i in range(k)] for h in hvals]
    N = lcm(*((v/gains[j]).denominator for a in mats for row in a
              for j,v in enumerate(row)))
    blocks = []
    for case,a in enumerate(mats):
        for i,row in enumerate(a):
            for j,x in enumerate(row):
                copies = N*abs(x)/gains[j]
                assert copies.denominator == 1
                left, right = F(j,m), F(j+1,m)
                lead, rival = (right, left) if x > 0 else (left, right)
                for y in (0,1):
                    blocks.append(dict(active=case, count=int(copies), rival=i+1, y=y,
                                       lead=abs(y-lead), report=abs(y-rival)))
    n = sum(b['count'] for b in blocks)
    scores = []
    details = []
    for case,a in enumerate(mats):
        S = [[0]*(d+1) for _ in range(k+1)]
        for b in blocks:
            p = [b['lead']]*(k+1)
            if b['active'] == case:
                p[b['rival']] = b['report']
            assert all((v*m).denominator == 1 and 0 <= v <= 1 for v in p)
            row, unit = matrix([dict(p=p,y=b['y'])], m, True, m)
            for ii,line in enumerate(row):
                for jj,value in enumerate(line):
                    S[ii][jj] += b['count']*value
        U = unit*n
        scores.append([F(t[0],U) for t in S])
        for i in range(k):
            assert F(S[i+1][0]-S[0][0], U) == 2*N*delta/n
            assert [F(S[0][j+1]-S[i+1][j+1],U) for j in range(d)] == [
                2*N*v/n for v in a[i]]
        leader, results = analyze(S)
        assert leader == 0
        h = hvals[case]
        want = delta/(delta+h) if h >= 0 else None
        for ids,res in results.items():
            expected = F(1,3) if len(ids) == 1 else want
            assert res['t'] == vertices(*differences(S,0,ids)) == expected
        details.append(dict(case=case,h=h,joint_closed=want,status=results[1,2]['status']))
    assert all(s == scores[0] for s in scores)
    return dict(m=m,N=N,n=n,scores=scores[0],cases=details,blocks=blocks)

if __name__ == '__main__':
    count = check_limits()
    report = [grid(3),grid(10)]
    save(OUT/'grid.json',report)
    print('Dimension subset checks',count)
    for a in report:
        print('grid',a['m'],'integer scale',a['N'],'compressed rows',len(a['blocks']),
              'represented rows',a['n'],'Brier',*a['scores'])
