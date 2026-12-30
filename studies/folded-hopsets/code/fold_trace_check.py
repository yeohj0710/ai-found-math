"""Exact walk search on the folded line of coordinate changes."""
from collections import deque,Counter
from itertools import product

def check(d,reverse=True):
    side=list(range(1,d+1))
    moves=side+(side[::-1] if reverse else side)
    depth=lambda j:min(j,2*d-j)
    stat=Counter()
    for r in range(1,d+1):
        labels=[(j-1)*r//d for j in moves]
        for origin in range(2*d+1):
            dist={(origin,0):0}
            most={(origin,0):{-1:0}}
            queue=deque([(origin,0)])
            while queue:
                u,mask=queue.popleft()
                base=dist[u,mask]
                for v in [u-1,u+1]:
                    if not (0<=v<=2*d):continue
                    j=min(u,v)
                    h=labels[j]
                    new=v,mask|(1<<(moves[j]-1))
                    if new not in dist:
                        dist[new]=base+1
                        most[new]={}
                        queue.append(new)
                    if dist[new]==base+1:
                        nxt=most[new]
                        for last,val in most[u,mask].items():
                            nxt[h]=max(nxt.get(h,0),val+(h!=last))
            # Superset minima include traces that change a coordinate to itself.
            N=1<<d
            for end in range(2*d+1):
                best=[(1000,0)]*N
                for mask in range(N):
                    if (end,mask) in dist:
                        best[mask]=(dist[end,mask],-max(most[end,mask].values()))
                for j in range(d):
                    for mask in range(N):
                        best[mask]=min(best[mask],best[mask|1<<j])
                for mask,(steps,neg) in enumerate(best):
                    if not reverse:
                        if -neg>2*r-1:return d,r,origin,end,mask,steps,-neg
                        continue
                    p,q=sorted((depth(origin),depth(end)))
                    lo=min([p]+[i for i in range(d) if mask>>i&1])
                    hi=max(q,mask.bit_length())
                    if min(origin,end)<=d<=max(origin,end):hi=d
                    expected=2*(hi-lo)-(q-p)
                    assert expected==steps and steps<=2*d
                    assert -neg<=2*r-1,(d,r,origin,end,mask,steps,-neg)
                    stat['instances']+=1
                    stat['saturating']+=-neg==2*r-1
                    stat['empty']+=steps==0
    return stat

if __name__=='__main__':
    st=Counter()
    for d in range(1,9):st.update(check(d))
    print('folded',sorted(st.items()))
    failure=check(2,False)
    assert type(failure) is tuple
    print('unfolded witness d,r,start,end,mask,steps,runs',failure)
