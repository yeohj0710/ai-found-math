"""Balance any valid bidirectional description and verify recovery at every position.
Educational implementation with explicit arrays, not an optimized compressor."""
from balance import contour,balance,validate,compress
from check_phase import phase_word,ranks
from math import ceil,log

def unfold(text,phrases):
    f=[]
    for i,l,s in phrases:
        assert i==len(f) and l>=1
        if s is None:
            assert l==1
            f.append(None)
        else:
            assert s!=i and 0<=s<=len(text)-l
            f.extend(range(s,s+l))
    assert len(f)==len(text)
    return f

def ceil_root(n,t):
    a,b=0,n
    while b>a+1:
        v=(a+b)//2
        if v**t>=n: b=v
        else: a=v
    return b

def strategies(n,k,h,sigma):
    d=(n+k-1)//k
    chunk=1
    while sigma**(4*(chunk+1))<=k: chunk+=1
    for base,extra in [(1,0),(chunk,1)]:
        if h<extra or (extra and base==1): continue
        H=h+1-extra
        target=(d+base-1)//base
        t=min(H,max(1,ceil(log(target))))
        a=max(2,ceil_root(target,t))
        ws=[d]
        for j in range(t-1,0,-1):
            w=base*a**j
            if w<ws[-1]: ws.append(w)
        yield ws,True,extra,base
        for levels in range(1,(target-1).bit_length()+1):
            b=ceil_root(target,levels)
            if (4*b+2)*levels<=H-1:
                ws=[d]
                for j in range(levels-1,-1,-1):
                    w=base*b**j
                    if w<ws[-1]: ws.append(w)
                yield ws,False,extra,base
                break

def dictionary(text,f,chunk):
    k=0
    reps={}
    while k<len(f):
        if f[k] is not None:
            k+=1
            continue
        j=k+1
        while j<len(f) and j<k+chunk and f[j] is None: j+=1
        a=tuple(text[k:j])
        if a in reps:
            f[k:j]=range(reps[a],reps[a]+len(a))
        else:
            reps[a]=k
        k=j

def solve(text,phrases,h):
    assert h>=0
    n=len(text)
    old=validate(text,unfold(text,phrases))
    p,roots=contour(n,phrases)
    k=len(phrases)
    candidates=[]
    if max(old)<=h: candidates.append((phrases,old))
    for ws,fast,extra,base in strategies(n,k,h,max(2,len(set(text)))):
        ph,dep=balance(text,p,roots,ws,fast)
        if extra:
            f=unfold(text,ph)
            dictionary(text,f,base)
            ph=compress(f)
            dep=validate(text,f)
        assert max(dep)<=h
        candidates.append((ph,dep))
    return min(candidates,key=lambda x:(len(x[0]),max(x[1])))

def rotation(n):
    text=phase_word(n)
    rank,order=ranks(n)
    succ=[order[(rank[x]+1)%n] for x in range(n)]
    initial=compress([y if text[x]==text[y] else None for x,y in enumerate(succ)])
    return text,initial

if __name__=='__main__':
    n=4096
    a,b=rotation(n)
    print('n',n,'input phrases',len(b),'depth',max(validate(a,unfold(a,b))))
    for h in [0,1,2,3,6,10,24,50,100,200,500,2500]:
        t,d=solve(a,b,h)
        print('budget',h,'phrases',len(t),'max',max(d),'sum',sum(d))
