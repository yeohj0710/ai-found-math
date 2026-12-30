"""Check the arithmetic ambiguity argument and energy minimizers on tiny grids."""
from itertools import product, combinations
from collections import defaultdict
from random import Random
rng=Random(67231)

def check_tags(p,d,B):
    vec=list(product(range(B),repeat=d))
    seen={}
    for a,z in product(vec,repeat=2):
        tags=[tuple((p-i)*x+i*y for x,y in zip(a,z)) for i in range(p+1)]
        for i,j in combinations(range(p+1),2):
            key=(i,tags[i],j,tags[j])
            assert key not in seen or seen[key]==(a,z)
            seen[key]=(a,z)
        for _ in range(2):
            group=[rng.randrange(p) for tag in tags]
            i,j=next((i,j) for i,j in combinations(range(p+1),2) if group[i]==group[j])
            assert seen[i,tags[i],j,tags[j]]==(a,z)
    return len(seen)

def energy(p,d,B):
    vec=list(product(range(B),repeat=d))
    answer=0
    for a in vec:
        x0=tuple(p*v for v in a)
        current={x0:(0,1,[x0])}
        for i in range(d*p):
            idx=i%d
            nxt={}
            for x,(w,cnt,path) in current.items():
                for b in range(p*B):
                    y=x[:idx]+(b,)+x[idx+1:]
                    q=w+1+(x[idx]-b)**2
                    if y not in nxt or q<nxt[y][0]:
                        nxt[y]=(q,cnt,path+[y])
                    elif q==nxt[y][0]:
                        q0,c0,path0=nxt[y]
                        nxt[y]=(q0,cnt+c0,path0)
            current=nxt
        for z in vec:
            y0=tuple(p*v for v in z)
            w,cnt,path=current[y0]
            tags=[tuple((p-i)*x+i*y for x,y in zip(a,z)) for i in range(p+1)]
            assert w==p*(d+sum((x-y)**2 for x,y in zip(a,z)))
            assert cnt==1 and path[::d]==tags,(a,z,w,cnt,path)
            answer+=1
    return answer

def round_counterexample():
    # If the external vectors are not p multiples the interpolation argument can fail.
    paths=[(0,0,0),(0,0,1)]
    assert paths[0][:2]==paths[1][:2] and paths[0][-1]!=paths[1][-1]
    for a,b,z in paths:
        assert (b-a)**2+(z-b)**2==min((r-a)**2+(z-r)**2 for r in range(2))
    return paths

if __name__=='__main__':
    total=records=0
    for p,d,B in product(range(2,7),range(1,4),range(2,5)):
        records+=check_tags(p,d,B)
        if d==1 or (d==2 and p*B<=15) or (d==3 and p*B<=6):
            total+=energy(p,d,B)
    print('DP shortest paths',total,'tag pairs',records)
    print('counterexample without multiples',round_counterexample())
