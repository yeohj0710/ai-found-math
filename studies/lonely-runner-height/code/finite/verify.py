"""Run from any directory after building scan. No network, file writes or solver."""
from collections import Counter
from pathlib import Path
from subprocess import run
import sys,os,hashlib
import proofs,arithmetic
if not __debug__:raise SystemExit("Assertions must be enabled")
root=Path(__file__).resolve().parent
def execute(mode,records=()):
    exe=root/('scan.exe' if os.name=='nt' else 'scan')
    q=run([str(exe),mode],cwd=root,input=''.join(s+'\n'for s in records),
          text=True,encoding='ascii',capture_output=True)
    if q.returncode:raise RuntimeError((mode,q.returncode,q.stdout[-300:],q.stderr[-1000:]))
    rows=q.stdout.splitlines()
    assert rows and not q.stderr
    return rows[:-1],rows[-1].split()
def main():
    for name in ['rays.txt','rays.rup','weights.txt']:
        print(name,hashlib.sha256((root/name).read_bytes()).hexdigest(),flush=True)
    arithmetic.run()
    proofs.all_rays()
    w=set(proofs.certs())
    left,end=execute('blocks')
    assert end[0]=='counts'
    n=list(map(int,end[1:]))
    assert len(n)==11 and sum(n[1:10:2])==20000000-5000+1
    assert n[8]==len(left)
    d={}
    for line in left:
        tag,*z=line.split()
        assert tag=='block'and len(z)==6
        a,b,*C=map(int,z)
        assert 5000<=a<=b<=20000000 and (a,b)not in d
        assert all(proofs.prime(2*a+c)for c in C)
        assert sorted((2*a+c)%8 for c in C)==[1,3,5,7]
        assert 2*a+C[0]>2*b+b//5000 and C[0]-2*(b-a)>=31 and C[-1]*8<=a
        d[a,b]=line
    assert w<=d.keys()
    assert sorted(d)==list(d) and all(b<a1 for (_,b),(a1,_)in zip(d,list(d)[1:]))
    assert sum(b-a+1 for a,b in d)==n[9]
    print('Blocks, populations, maximum offset',n,flush=True)
    items=[v for k,v in d.items() if k not in w]
    errors=[]
    for i in range(0,len(items),24):
        batch=items[i:i+24]
        rem,end=execute('rays',batch)
        assert end==['processed',str(len(batch))]
        errors.extend(rem)
    print('Extra implications',len(items),'blocks,',sum(b-a+1 for a,b in d if (a,b)not in w),'populations')
    print('Integer certificates',len(w),'blocks,',sum(b-a+1 for a,b in w),'populations')
    assert not errors,errors
    print('PASS all local checks, including 5000 <= N <= 20000000')
if __name__=='__main__':main()
