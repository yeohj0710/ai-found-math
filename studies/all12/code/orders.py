"""Additional witnesses. Derive exact length labels and test both directions.
All representatives are verified independently. Feed patterns.txt as first argument.
"""
from itertools import product
from collections import Counter
from pathlib import Path
import sys

def need(b):
    if not b:raise ArithmeticError("invalid pattern")

# A count triple (i,j,k) denotes length i*a+j*b+k*c. All comparisons with 1
# can be done exactly, by subtracting 24 and comparing X+Y sqrt(13) with zero.
def sign(x,y):
    if x*y>=0: return (x+y>0)-(x+y<0)
    return (1 if x>0 else -1)*(1 if x*x>13*y*y else -1)
# Encode differences in each chain by simple additive integer lengths.
# Check the correspondence once on ALL possible count triples.
sizes=[565741454,434258546,717129273]
for i,j,k in product(range(7),range(5),range(3)):
    h=sign(14*i-2*j+5*k-24,-2*i+2*j+k)
    z=i*sizes[0]+j*sizes[1]+k*sizes[2]-2000000000
    need((z>0)-(z<0)==h)

def transforms(p):
    for z in [p,tuple(p.index(j) for j in range(12))]:
        for r in [z,z[::-1]]:
            yield r
            yield tuple(11-i for i in r)

def fit(p,v):
    # Place square i to the right of every previous increasing predecessor
    # and above every previous decreasing predecessor. Equivalent to bounding
    # the longest increasing and decreasing chain sums separately.
    hi=[];lo=[]
    for i,x in enumerate(p):
        a=b=0
        for j in range(i):
            if p[j]<x:a=max(a,hi[j])
            else:b=max(b,lo[j])
        hi.append(a+v[i]);lo.append(b+v[i])
        if max(a,b)+v[i]>2000000000:return False
    return True

def run():
    seen=set();counts=Counter();orbits=0;reps=0;examples=[]
    for line in Path(sys.argv[1] if len(sys.argv)>1 else 'sharp.txt').read_text().splitlines():
        label,*args=line.split()
        p=tuple(int(t,12) for t in label)
        need(len(p)==12 and set(p)==set(range(12)))
        F,G,T,H,J=map(int,args)
        R=4095^(F|G);U=R^T
        need(F&G==0 and H&J==T and H&R==J&R==T and T.bit_count()==2)
        for m,n in zip((F,G,H,J,R^(T&-T),R^(T&(T-1))),(4,4,4,4,3,3)):
            z=[x for i,x in enumerate(p) if m>>i&1]
            need(len(z)==n and z in [sorted(z),sorted(z,reverse=True)])
        B=(H|J)^T
        v=[sizes[2] if U>>i&1 else sizes[1] if B>>i&1 else sizes[0] for i in range(12)]
        need([v.count(s) for s in sizes]==[6,4,2])
        if not fit(p,v):continue
        forms=set(transforms(p))
        need(p==min(forms) and p not in seen)
        seen.add(p);counts[len(forms)]+=1;reps+=1;orbits+=len(forms)
        examples.append(line)
    print("Feasible representatives",reps,"permutations",orbits,"by orbit size",dict(counts))
    if '--export' in sys.argv:Path('witnesses.txt').write_text('\n'.join(examples)+'\n',encoding='ascii')
if __name__=='__main__':run()
