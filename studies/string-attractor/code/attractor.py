"""Deterministic weighted marking. Positions are zero-based. Uses only standard libraries."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from heapq import heapify, heappop, heappush, merge
from anchors import Suffixes, families, split_boxes


@dataclass
class Result:
    positions: list
    cost: object
    counts: dict
    tickets: list
    certificates: list
    requests: list


def costkey(gain,cost):
    return -Fraction(gain)/cost


def neighborhoods(suf,rev,requests,costs,stats):
    n = suf.n
    positions,words = [],[]
    pos_ids = [[] for _ in range(n)]
    word_ids = [[] for _ in requests]
    def cell(data,rows):
        pset = tuple(sorted({p for x,y,d,p in data}))
        ids = {i for k,i in rows}
        idx = len(positions)
        positions.append(pset)
        words.append(ids)
        for p in pset:
            pos_ids[p].append(idx)
        for w in ids:
            word_ids[w].append(idx)
        stats['cell_memberships']+=len(pset)+len(ids)
    for key,events,boxes in families(suf,rev,requests,[1]*n,[c is not None for c in costs]):
        stats['first_events']+=len(events)
        split_boxes(events,boxes,cell,n)
    stats['cells'] = len(positions)
    return positions,words,pos_ids,word_ids


def pay_first(suf,rev,requests,costs,r,stats,check=None,support=None):
    n=suf.n
    positions,words,pos_ids,word_ids=neighborhoods(suf,rev,requests,costs,stats)
    if support is not None:
        support.extend((positions,[tuple(sorted(z)) for z in words],pos_ids,word_ids))
    free = {p for p,c in enumerate(costs) if c==0}
    free_cells = {j for p in free for j in pos_ids[p]}
    gratis = {i for j in free_cells for i in words[j]}
    remaining = set(range(len(requests)))-gratis
    if any(not word_ids[i] for i in remaining):
        raise ValueError("A requested factor has no allowed position")
    count = [0]*n
    weights = [(1<<r) if i in remaining else 0 for i in range(len(requests))]
    actual,broadcast,gain = [],[],[0]*n
    for j,where in enumerate(positions):
        words[j]={i for i in words[j] if i not in gratis}
        total = len(words[j])*(1<<r)
        actual.append(total)
        broadcast.append(total)
        for p in where:
            gain[p]+=total
    capacity = [len(row) for row in words]
    def entry(p):
        return costkey(gain[p],costs[p]),p,gain[p]
    heap = [entry(p) for p in range(n) if gain[p] and p not in free]
    heapify(heap)
    unfinished=len(remaining)
    while unfinished:
        _,p,snapshot=heappop(heap)
        if gain[p]!=snapshot:
            continue
        seen = {i for j in pos_ids[p] for i in words[j]}
        if check:
            check(p,seen,weights,gain,broadcast)
        assert seen
        count[p]+=1
        assert count[p]<=r
        stats['ticket_steps']+=1
        affected={p}
        for w in seen:
            prev=weights[w]
            weights[w]=prev//2
            if weights[w]==1:
                weights[w]=0
                unfinished-=1
            for j in word_ids[w]:
                if not weights[w]:
                    words[j].remove(w)
                    # Iteration over a sparse hash set can scan abandoned slots.
                    if 2*len(words[j]) < capacity[j]:
                        words[j] = {i for i in words[j]}
                        capacity[j] = len(words[j])
                actual[j]-=prev-weights[w]
                if 2*actual[j]<broadcast[j]:
                    diff=broadcast[j]-actual[j]
                    broadcast[j]=actual[j]
                    stats['refreshes']+=1
                    for q in positions[j]:
                        gain[q]-=diff
                        affected.add(q)
        for q in affected:
            if gain[q]:
                heappush(heap,entry(q))
    stats['gratis_rows']=len(gratis)
    return count,free,sorted(remaining)


def choose_sets(suf,rev,requests,costs,count,q,S,stats,trace=None):
    n=suf.n
    starts=[0]
    for v in count:
        starts.append(starts[-1]+v)
    chosen={}
    price=[S+n*c*y if y else S for c,y in zip(costs,count)]
    for key,events,boxes in families(suf,rev,requests,price,count):
        stats['second_events']+=sum(count[e[3]] for e in events)
        lists=[[] for _ in boxes]
        def cell(P,Q):
            # Total order by y, then x, distance, and position, with ticket ID last.
            rows=sorted((y,x,d,p) for x,y,d,p in P)
            for i in Q:
                lists[i[1]].append(rows)
        split_boxes(events,[(b,i) for i,(b,_) in enumerate(boxes)],cell,n)
        for i,(_,rid) in enumerate(boxes):
            if rid in chosen:
                continue
            ids=set()
            first=[]
            for y,x,d,p in merge(*lists[i]):
                if len(ids)==q:
                    break
                for u in range(starts[p],starts[p+1]):
                    first.append((y,x,d,p,u))
                    ids.add(u)
                    if len(ids)==q:
                        break
            if len(ids)==q:
                chosen[rid]=tuple(sorted(ids))
                if trace:
                    trace(key,events,boxes[i],starts,first,chosen[rid])
    assert len(chosen)==len(requests)
    return sorted(set(chosen.values()))


def repair(sets,count,costs,q,S,stats):
    who=[p for p,t in enumerate(count) for _ in range(t)]
    n=len(count)
    by_pos=[[] for _ in range(n)]
    best=[]
    gains=[0]*n
    members=[]
    for i,row in enumerate(sets):
        ps=tuple(sorted({who[u] for u in row}))
        members.append(ps)
        chosen=min((costs[p],p) for p in ps)
        best.append(chosen)
        for p in ps:
            gains[p]+=chosen[0]
            by_pos[p].append(i)
    P=sum(c for c,p in best)
    stats['initial_repairs']=str(P)
    def entry(p):
        return costkey(gains[p],costs[p]),p,gains[p]
    heap=[entry(p) for p in range(n) if gains[p]]
    heapify(heap)
    todo=set(range(len(sets)))
    paid=set()
    while q*P>S:
        _,p,value=heappop(heap)
        if gains[p]!=value:
            continue
        assert S*value>=q*P*costs[p]
        paid.add(p)
        changed=set()
        for i in by_pos[p]:
            if i not in todo:
                continue
            todo.remove(i)
            P-=best[i][0]
            for a in members[i]:
                gains[a]-=best[i][0]
                changed.add(a)
        for a in changed:
            if gains[a]:
                heappush(heap,entry(a))
    stats['greedy_positions']=len(paid)
    stats['final_repairs']=len(todo)
    for i in todo:
        paid.add(best[i][1])
    return paid


def minimal(selected,costs,support):
    """Delete a position if its loss empties no request. Each critical cell is scanned once."""
    positions,words,pos_ids,word_ids=support
    left=[sum(p in selected for p in pos) for pos in positions]
    active=[sum(left[j]>0 for j in ids) for ids in word_ids]
    assert all(active)
    keep=set(selected)
    for p in sorted(selected,key=lambda x:(-costs[x],x)):
        loss=Counter(i for j in pos_ids[p] if left[j]==1 for i in words[j])
        if any(active[i]==v for i,v in loss.items()):
            continue
        keep.remove(p)
        for i,v in loss.items():
            active[i]-=v
        for j in pos_ids[p]:
            left[j]-=1
    return keep


def solve(text,costs=None,k=None,strict=False,requested=None,*,prune=True,check=None,trace=None):
    """Cover all nonempty factors or those of length <=k (exactly k if strict).
    Optional requested gives (start,length) pairs. Keep one witness per distinct word. None prices are forbidden.
    Text may be bytes, a string, or an iterable of ordered integer symbols.
    Integer or Fraction prices are supported. A missing price sequence means unit costs.
    """
    if isinstance(text,str):
        text=list(map(ord,text))
    text=list(text)
    if any(not isinstance(x,int) or x<0 for x in text):
        raise ValueError("Use nonnegative integer symbols")
    n=len(text)
    if costs is None:
        costs=[1]*n
    costs=list(costs)
    if len(costs)!=n or any(c is not None and
                          (not isinstance(c,(int,Fraction)) or c<0) for c in costs):
        raise ValueError("Supply n nonnegative rational prices or None")
    if k is None:
        k=n
    if not n and not requested:
        return Result([],0,{},[],[],[])
    if not 1<=k<=n:
        raise ValueError("Invalid length limit")
    suf,rev=Suffixes(text),Suffixes(text[::-1])
    if requested is None:
        req=list(suf.requests(k,strict))
    else:
        # Equal factors have one suffix interval. Keep the first witness.
        unique={}
        for a,m in requested:
            if not (0<=a and 1<=m and a+m<=n):
                raise ValueError("Out-of-bounds request")
            unique.setdefault((m,suf.box(a,m)[0]),(a,m))
        req=list(unique.values())
    q=(n+1).bit_length()
    r=4*q
    stats=Counter(rows=len(req),q=q)
    support=[] if prune else None
    count,free,remaining=pay_first(suf,rev,req,costs,r,stats,check,support)
    selected=set(free)
    sets=[]
    if remaining:
        S=sum(w*v for w,v in zip(costs,count) if v)
        stats['ticket_price']=str(S)
        sets=choose_sets(suf,rev,[req[i] for i in remaining],costs,count,q,S,stats,trace)
        stats['sets']=len(sets)
        selected.update(repair(sets,count,costs,q,S,stats))
    if prune:
        stats["before_pruning"]=len(selected)
        selected=minimal(selected,costs,support)
    return Result(sorted(selected),sum(costs[p] for p in selected),dict(stats),count,sets,req)
