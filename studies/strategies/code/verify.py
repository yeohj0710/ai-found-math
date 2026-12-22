"""Run with python verify.py in this directory after compiling check.rs."""
from pathlib import Path
from itertools import combinations
import subprocess, sys
root=Path(__file__).resolve().parent
exe=Path(sys.argv[1]).resolve()
for n, filename, count in [(8,'badger-table-5-2.txt',23),(9,'witnesses.txt',25)]:
    if not (root/filename).exists():
        print(n,'tiles: skipped,',filename,'is not included (see README.md)');continue
    rows=[tuple(map(int,r.split())) for r in (root/filename).read_text().splitlines()]
    if len(rows)!=count or not all(len(r)==n+1 and min(r)>0 and list(r)==sorted(r,reverse=True) for r in rows):
        raise ValueError(filename)
    sums=[tuple(x+y for x,y in zip(a,b)) for a,b in combinations(rows,2)]
    batch=rows+[(a[0]-1,)+a[1:] for a in rows]+sums
    s=''.join(' '.join(map(str,r))+'\n' for r in batch)
    got=subprocess.check_output([str(exe)],input=s,text=True).split()
    if got != ['1']*count+['0']*(count+len(sums)):
        raise RuntimeError('unexpected result in '+filename)
    print(n, 'tiles:', count, 'feasible, all tight,',len(sums),'infeasible sums')
