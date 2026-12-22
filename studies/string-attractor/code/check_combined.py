"""Run the covering algorithm on actual binary inputs from the lower-bound generator."""
from itertools import combinations
from collections import Counter
from attractor import solve
from attractor_lower import set_encoding
from check_att_lower import missed
import json


def main():
    stats = Counter()
    cases = [
        (1,[(set([0]),1)]),
        (2,[({0},1),({1},1)]),
        (2,[({0},1),({1},1),({0,1},1)]),
        (3,[(set(g),1) for g in combinations(range(3),2)]),
        (3,[({0},1),({1,2},1),({0,1},1),({2},1)]),
        (3,[({0},1),({1},1),({2},1),({0,1,2},2)]),
    ]
    for m,choices in cases:
        T,W,C,P,colors = set_encoding(m,choices)
        n=len(T)
        opt=min(sum(c for g,c in A) for i in range(1,len(choices)+1)
                for A in combinations(choices,i) if len(set.union(*(g for g,c in A)))==m)
        for variant in ('prices','forbid','zero'):
            c=[None if v==n**5 and variant!='prices' else
               0 if v==1 and variant=='zero' else v for v in C]
            result=solve(T,c)
            marks=set(result.positions)
            assert not missed(T,[p in marks for p in range(n)])
            assert not any(C[i]==n**5 for i in marks)
            ids=marks.intersection(P)
            assert len(set.union(set(),*(P[i][0] for i in ids)))==m
            val=sum(P[i][1] for i in ids)
            assert val>=opt and val*n*n<=result.cost<=val*n*n+n
            stats['cases']+=1
            stats['max_len']=max(n,stats['max_len'])
            stats['optimal_designated_cost']+=int(val==opt)
            stats['num_designated']+=len(ids)
            stats['max_ticket_count']=max(sum(result.tickets),stats['max_ticket_count'])
            stats['retained_requests']+=len(result.requests)
    answer=solve(b"mississippi")
    assert answer.positions==[0,5,7,9] and answer.cost==4
    print(json.dumps(dict(stats),sort_keys=True))


if __name__=='__main__':
    main()
