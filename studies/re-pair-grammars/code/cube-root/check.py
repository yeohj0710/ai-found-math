"""Tests for Section 7 of paper 4 (Re-Pair, pairs counted with overlaps).

For random words and random ties it checks that the largest count q never increases,
that a step removes at least q/2 cuts, that |M_t| <= q_s - q_t, and Lemma 5 for all
pairs of equal windows. Usage: python -B check.py [words] [seed]
"""
import random
import sys

def run(w,rng):
    n=len(w); cuts=[list(range(n+1))]; st=[]          # st[t]=(pair words,q,removed)
    while len(cuts[-1])>2:
        C=cuts[-1]; ty={}
        for i in range(1,len(C)-1): ty.setdefault((w[C[i-1]:C[i]],w[C[i]:C[i+1]]),[]).append(C[i])
        q=max(map(len,ty.values())); pr=rng.choice([p for p in ty if len(ty[p])==q])
        rem=set(); i=1
        while i<len(C)-1:
            if (w[C[i-1]:C[i]],w[C[i]:C[i+1]])==pr: rem.add(C[i]); i+=2
            else: i+=1
        st.append((pr,q,rem)); cuts.append([c for c in C if c not in rem])
    return cuts,st
def types(w,C): return {C[i]:(w[C[i-1]:C[i]],w[C[i]:C[i+1]]) for i in range(1,len(C)-1)}
def test(w,rng,cnt):
    cuts,st=run(w,rng); R=len(st); S=[set(c) for c in cuts]; T=[types(w,c) for c in cuts]; n=len(w)
    for t in range(R):
        q,f=st[t][1],len(st[t][2]); assert 2*f>=q and (t==0 or q<=st[t-1][1])
    M={}
    for t in range(R):
        for s in range(t+1):
            taus={T[s][c] for c in st[t][2]}; assert len(taus)==1; tau=taus.pop()
            m={c for c in S[t] if T[s].get(c)==tau and T[t].get(c)!=st[t][0]}
            assert len(m)<=st[s][1]-st[t][1] and not(m&st[t][2]); M[s,t]=m
    # o at a, o' at b, same word of length l; o keeps offset 0 and y, o' loses y at step t0
    for a in range(n):
        for b in range(n):
            if a==b: continue
            for l in range(2,n-max(a,b)+1):
                if w[a:a+l]!=w[b:b+l]: break
                for y in range(1,l):
                    if a+y not in S[0]: continue
                    t0=next((t for t in range(R) if b+y in st[t][2]),None)
                    if t0 is None or a+y not in S[t0+1] or a not in S[t0+1]: continue
                    for s in range(t0+1):
                        if not all(x in S[s] for x in(a,a+l,b,b+l)): continue
                        pr=st[t0][0]; ok=False
                        if a+y in M[s,t0]: ok='missed y'
                        else:
                            assert pr[0]==pr[1]; A=pr[0]; k=len(A); c=y
                            while True:
                                for o in(a,b): assert T[t0][o+c]==pr
                                c-=k; assert c>=0
                                if c==0:
                                    assert (y//k)%2==0 and y%k==0; ok='run from 0'; break
                                x,z=T[t0].get(a+c)==pr,T[t0].get(b+c)==pr
                                if x and z: continue
                                assert x!=z; assert ((b+c) if x else (a+c)) in M[s,t0]; ok='missed c'; break
                        cnt[ok]=cnt.get(ok,0)+1
rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1); words=int(sys.argv[1]) if len(sys.argv)>1 else 1500; cnt={}
for _ in range(words):
    m=rng.randint(6,34); al='abc'[:rng.randint(1,3)]
    if rng.random()<.5: w=''.join(rng.choice(al) for _ in range(m))
    else:
        bl=[''.join(rng.choice(al) for _ in range(rng.randint(1,5))) for _ in range(2)]; w=''.join(rng.choice(bl)*rng.randint(1,4) for _ in range(8))[:m]
    test(w,rng,cnt)
assert set(cnt)=={'missed y','missed c','run from 0'}
print('PASS',words,'words, cases of Lemma 5:',dict(sorted(cnt.items())))
