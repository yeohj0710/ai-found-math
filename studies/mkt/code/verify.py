"""MKT01, MKT02 and MKT04 certificates. Python 3.9 or later, no external packages.
Use python verify.py [1|2|4]. With no argument all three instances are verified.
"""
import hashlib
from itertools import product,combinations
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json
import sys
from fractions import Fraction
REF = {4: "eff351759858fd486a8ecd022d9b4527639a15ca25f1c5252d2eb0e9caf44827",
       1: "584be865f819067cca1571c9db7be4414ffee1ba8939edf44ff7b14f9e69425e",
       2: "863e07099bf1d6f6b2b27e399ba4a2e5e03f3dd86cf0c623b577423e2294785f"}


def require(ok, error):
    if not ok:
        raise ValueError(error)

HERE=Path(__file__).resolve().parent


def check(idx,H,depth,extra_job=0):
    raw=(HERE/f'MKT0{idx}.json').read_bytes()
    require(hashlib.sha256(raw).hexdigest()==REF[idx],"Input checksum failed")
    data=json.loads(raw)
    jobs=data['jobs']
    T=[[int(t) for t in row] for row in data['travel']]
    P=[r[0] for r in T]
    m=len(T)
    require(all(T[i][j]>=P[i]-P[j] for i in range(m) for j in range(m)), "Potential")
    require(all(p>=1 for job in jobs for op in job for v,p in op),"Processing time")
    require(T==data['travel'] and all(T[i][j]>0 or i==j for i in range(m) for j in range(m)),"Travel")
    # Maximum possible adjusted work on the remaining prefix of this vehicle.
    @lru_cache(None)
    def capacity(loc,t,cut):
        return max([0]+[P[w]+min(cut,t-T[w][loc]) for w in range(1,m)])
    def sequence(path):
        r=[];u=0;early=cost=0
        for v,p in path:
            if u!=v:
                early+=T[u][v];cost+=T[u][v]+P[v]-P[u]
                r.append((u,v,early,0,cost))
                u=v
            r[-1]=(*r[-1][:3],r[-1][3]+p,cost)
            early+=p
        return tuple(r)
    paths=[sorted({sequence(path) for path in product(*job)},key=lambda r:r[-1][4]) for job in jobs]
    if idx==1 and H==173:
        print('Secondary test allowing one extra trip on job',extra_job)
        require(sum(min(map(len,ps)) for ps in paths)==33,"Minimum trips")
        paths=[[r for r in ps if len(r)<=min(map(len,ps))+(j==extra_job)]
               for j,ps in enumerate(paths,1)]
    mins=[l[0][-1][4] for l in paths];S=sum(mins)
    require(S+1-max(P)>H, "One vehicle needs separate treatment")
    trips=sum(min(map(len,ps)) for ps in paths)
    print("Minimum number of loaded trips",trips)
    require(trips>=depth,"Insufficient trips")
    # The globally latest delivery must be final for its job.
    # What if the other vehicle ends on a nonfinal delivery?
    D=[row[:] for row in T]
    for k in range(m):
        D=[[min(x,D[i][k]+D[k][j]) for j,x in enumerate(row)] for i,row in enumerate(D)]
    last=[];interior=[]
    for j,ps in enumerate(paths):
        for r in ps:
            u,v,_,p,c=r[-1]
            ex=c-mins[j]
            last.append((ex+p-P[v],j,u,v,p))
            later=0
            for a,b,_,w,_ in reversed(r):
                if later:
                    value=ex+w+later-P[b]
                    require(S+value+p-P[v]>2*H, "Both final deliveries on same job")
                    interior.append((value,j,v,p))
                later+=w+T[a][b]
    best=min(last)[0]
    print("Best nonfinal score",min(interior)[0],"best final",best)
    for value,j,v,p in interior:
        if S+value+best>2*H:continue
        for cost,h,u,z,q in last:
            if j==h or S+value+cost>2*H:continue
            # The second vehicle must deliver the remainder of j, then pick up h.
            extra=D[v][u]+T[u][z]+q-p
            require(S+value+cost+max(0,extra)>2*H,"Nonfinal case")
    print("Base costs",mins,"sum",S)
    if extra_job==5:
        require(H==173 and idx==1 and m==7 and len(jobs)==10,"Secondary case")
        require(sum(min(map(len,ps)) for ps in paths)>=32,"Depth")
        lines=[' '.join(map(str,row)) for row in T]+[str(2*H-S)]
        for j,ps in enumerate(paths):
            lines.append(str(len(ps)))
            for r in ps:
                lines.append(f'{r[-1][4]-mins[j]} {len(r)}')
                lines.extend(' '.join(map(str,block[:4])) for block in r)
        return '\n'.join(lines)+'\n'
    if idx==4:
        # At horizon 236 no work budget can be lost, even to waiting.
        budget=2*(H+1)-S
        require(min(interior)[0]+1-max(P)>budget,"Nonfinal endpoint at 236")
        require(all(c==mins[j] or c-mins[j]+p-P[v]+best>budget
                    for j,ps in enumerate(paths) for r in ps for u,v,_,p,c in [r[-1]]),
                "Terminal job with excess")
        endings=set()
        for a,j,u,v,p in last:
            if a+best>budget:continue
            for b,h,w,z,q in last:
                if j>=h:continue
                score=a+b+(min(p,q) if v==z else 0)
                if score>budget:continue
                require(score==budget and v!=3 and z!=3,"Residual budget or endpoint at 3")
                endings.add((j+1,h+1))
        require(endings=={(2,12),(2,14),(12,14)}, "End pairs")
        # All routes are minimal. Neither vehicle can make an empty move
        # to machine 3 from elsewhere, and no job can finish there.
        require(all(T[u][3]+P[3]>P[u] for u in range(m) if u!=3),"Entry to machine 3")
        require(all(r[-1][1]!=3 for j,ps in enumerate(paths) for r in ps if r[-1][4]==mins[j]),"Job ending at 3")
        # A first delivery at 3 would have no available load to take away.
        # This would leave too few arrivals for all later pickups there.
        short=[min(len(r) for r in ps if r[-1][4]==mins[j] and all(b[1]!=3 for b in r))
               for j,ps in enumerate(paths)]
        require(sum(short)==62,"Secondary objective")
        print("At 236, minimum loaded trips by job",short,"total",sum(short))
    if idx==2:
        require(trips==19,"Secondary objective")
    seen=Counter();arms=[None,None]
    jobs_left=[None]*len(jobs);windows=[[] for _ in T]
    def dfs(cut,R,k):
        if k>=depth:return True
        (x,s),(y,t)=arms
        slack=capacity(x,s,cut)+capacity(y,t,cut)-R
        if slack<0:return False
        seen[k]+=1
        for side in (0,1):
            loc,d=arms[side]
            other,td=arms[1-side]
            # Remaining path work excluding this job is independent of the chosen trip.
            for j,state in enumerate(jobs_left):
                if state is None:
                    deadline=H;cost=mins[j]
                elif not state[0]:continue
                else:
                    path,deadline=state;cost=path[-1][4]
                for path in (paths[j] if state is None else (state[0],)):
                    u,v,first,p,cum=path[-1]
                    if cum-cost>slack:break
                    newR=R-cost+(path[-2][4] if len(path)>1 else 0)
                    hi=min(cut,d-T[v][loc],deadline-p)
                    if hi<first:continue
                    # Pay for the earlier prefix from the two reduced time budgets.
                    lo=max(first,newR-capacity(other,td,hi)-P[u]+T[u][v])
                    if lo>hi:continue
                    queue=windows[v]
                    if p+sum(w for a,b,w in queue if a>=lo and b<=deadline)>deadline-lo:continue
                    queue.append((lo,deadline,p))
                    pick=hi-T[u][v]
                    arms[side]=(u,pick);jobs_left[j]=(path[:-1],pick)
                    if dfs(hi,newR,k+1):return True
                    queue.pop()
                    jobs_left[j]=state;arms[side]=(loc,d)
        return False
    for i,j in combinations(range(len(jobs)),2):
        for a in paths[i]:
            u,v,ear,p,c=a[-1]
            if c-mins[i]+p-P[v]+1-max(P)>2*H-S:continue
            for b in paths[j]:
                w,z,er,q,f=b[-1]
                mid=S-mins[i]-mins[j]+c+f
                if mid+p+q-P[v]-P[z]+(min(p,q) if v==z else 0)>2*H:continue
                if H-p<ear or H-q<er:continue
                e=H-p-T[u][v];g=H-q-T[w][z]
                arms[:]=[(u,e),(w,g)]
                jobs_left[i]=(a[:-1],e);jobs_left[j]=(b[:-1],g)
                margin=2*H-mid+P[v]+P[z]-p-q
                windows[v].append((H-p-margin,H,p))
                windows[z].append((H-q-margin,H,q))
                start=mid-(T[u][v]+P[v]-P[u])-(T[w][z]+P[z]-P[w])
                if dfs(H,start,2):
                    raise ValueError(("Unexcluded suffix",i,j,depth))
                jobs_left[i]=jobs_left[j]=None
                windows[v].pop();windows[z].pop()
    print(idx,H,"EXCLUDED",sum(seen.values()),sorted(seen.items()))

def upper(jobs, t, path, data_name):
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
            values = [Fraction(s) for s in parts[1:]]
            require(all(t.denominator == 1 for t in values), line)
            j, i, *row = map(int, values)
            dest = ops if kind == 'op' else rides
            require((j, i) not in dest, 'Duplicate ' + line)
            dest[j, i] = row
    require(headers.get('instance') == data_name, 'Instance name')
    machines = [[] for _ in range(len(t))]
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
    require(finish == Fraction(headers['makespan']), 'Claimed makespan')
    print('Operations', sum(map(len, machines)), 'trips', sum(map(len, vehicles)), 'finish', finish)
    return finish,sum(map(len,vehicles))


if __name__ == "__main__":
    for i in (list(map(int,sys.argv[1:])) or [4,2,1]):
        target,depth={1:(173,26),2:(124,6),4:(236,3)}[i]
        name=f"MKT0{i}"
        print(name,flush=True)
        check(i,target-1,depth)
        if i==1:check(1,173,3,0)
        d=json.loads((HERE/(name+'.json')).read_bytes())
        schedules=[name+'.sol'] + (['MKT02-19.sol'] if i==2 else [])
        for sol in schedules:
            end,nrides=upper(d['jobs'],[list(map(int,row)) for row in d['travel']],HERE/sol,name)
            require(nrides=={'MKT01.sol':35,'MKT02.sol':20,'MKT02-19.sol':19,'MKT04.sol':62}[sol], 'Trip count')
            require(end==target, 'Expected certificate not found')
        print("VERIFIED OPTIMUM",name,target,flush=True)

