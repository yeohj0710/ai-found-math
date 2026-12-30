"""Exact search for common ordered hierarchies of two keyed trees on the same vertices.

The bit masks enumerate optional stops, then all ordered partitions of the passed subset.
The dynamic program does not rely on the binary subdivision of the upper bound.
"""
from functools import cache
from itertools import product
from collections import Counter
def common(k,base_i,lo,hi,mode,ban_witness):
    # Spine 0,...,i+hi. The leaf sits in one of two gaps. A guard starts at 0.
    i=base_i
    top=i+hi
    w=top+1
    p=[-1]+list(range(top))+[i]
    A=[100*j for j in range(top+1)]+[100*(i+lo)+41]
    B=A[:-1]+[100*(i+hi)+41]
    if mode!='absent':
        p+=[0]
        A.append(21)
        B.append(100*(i+lo+1)+21)
        for t in range(k if mode=='guard' else 0):
            p.append(len(p)-1)
            z=100*(top-1)+51+t
            A.append(z);B.append(z)
    n=len(p)
    assert all(C[v]>C[p[v]] for v in range(1,n) for C in (A,B))
    assert len(set(A))==len(set(B))==n
    ar=sorted(range(n),key=A.__getitem__)
    br=sorted(range(n),key=B.__getitem__)
    paths=[]
    for v in range(n):
        mask=0
        for _ in range(k):
            if v<0:break
            mask|=1<<v
            v=p[v]
        else:paths.append(mask)
    # An admissible witness has the first main position near the parent and
    # includes all main positions up through the larger gap.
    def forced(mask):
        spine=mask&((1<<(top+1))-1)
        if not spine:return False
        c=(spine&-spine).bit_length()-1
        return (max(i-k+3,0)<=c<=i+lo+1 and
                spine==((1<<(top+1))-(1<<c)))
    states=0;choices=0
    @cache
    def solve(mask):
        nonlocal states,choices
        states+=1
        if ban_witness and forced(mask):return False
        a=[v for v in ar if mask>>v&1]
        b=[v for v in br if mask>>v&1]
        if a==b:return True
        must=0
        for path in paths:
            if mask&path==path:must|=path
        if not must:return True
        spare=mask^must
        x=0
        while True:
            passed=x|must;choices+=1
            order1=[1<<v for v in a if passed>>v&1]
            order2=[1<<v for v in b if passed>>v&1]
            # Only prefixes agreeing as sets can be boundaries in both orders.
            s=t=0
            prefixes=[0]
            for y,z in zip(order1,order2):
                s|=y;t|=z
                if s==t:prefixes.append(s)
            ok=[0]
            for end in prefixes[1:]:
                if any(end^start!=mask and solve(end^start) for start in ok):
                    ok.append(end)
            if ok[-1]==passed:return True
            if x==spare:break
            x=(x-spare)&spare
        return False
    ans=solve((1<<n)-1)
    return ans,states,choices

def run():
    count=Counter()
    for k in (2,3,4):
        for i in (k-1,k,k+1):
            for lo,extra in product((1,2),(3,4)):
                hi=lo+extra
                for mode,ban in (('absent',False),('absent',True),('guard',False),('unguarded',False)):
                    ans,states,choices=common(k,i,lo,hi,mode,ban)
                    count['pairs']+=1
                    count['states']+=states;count['passed subsets']+=choices
                    key=mode+('/avoid' if ban else '')
                    count[key]+=int(ans)
                    if ban or mode=='guard':assert not ans,(k,i,lo,hi,mode,ban)
                    if mode=='absent' and not ban:assert ans,(k,i,lo,hi)
                    if mode=='unguarded' and k>2:assert ans,(k,i,lo,hi)
    for key,z in count.items():print(key,z)
if __name__=='__main__':run()
