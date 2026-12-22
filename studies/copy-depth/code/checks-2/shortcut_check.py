"""Exercise section 7 (packed shortcuts): few pieces, long cycles, large a. Stops by itself after 50 s."""
import time, random
import own_check as o
t0=time.time(); rnd=random.Random(7); tests=0; hit=0
def swap_letters(l,cuts):
    """interval exchange on [0,l) cut into len(cuts)+1 letters by position in the exchanged circle; returns same-letter permutation"""
    od,R=o.ranks(l); cl=sorted(cuts)+[l]; T=[0]*l; w=[0]*l; a=0; marks=[]
    for c,b in enumerate(cl):
        cyc=od[a:b]
        for i,x in enumerate(cyc): T[x]=cyc[(i+1)%len(cyc)]; w[x]=c
        marks.append(cyc[0]); a=b
    return T,marks,w
while time.time()-t0<50:
    l=rnd.randrange(400,2500)
    z=o.rot(l).count(0)
    cuts=[z] if rnd.random()<.5 else sorted(set([z]+[rnd.randrange(1,l) for _ in range(rnd.randrange(1,3))]))
    T,marks,w=swap_letters(l,cuts)
    D=set(marks)|{x for x in range(l) if x==0 or T[x]!=T[x-1]+1}
    r=rnd.randrange(1,9); d=min(l,r*rnd.randrange(6,60))
    if d<=r: continue
    before=o.MAXR['ch']; o.lemma5(T,D,d,r,w); tests+=1; hit+=o.MAXR['ch']>before
print('layers',tests,'layers using shortcuts',hit,o.MAXR,round(time.time()-t0,1),'s')
