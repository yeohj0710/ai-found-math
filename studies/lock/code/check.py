"""Generates exact witnesses using Fractions. Python 3.10+, no dependencies."""
import json,math,itertools
from fractions import Fraction as Q
from pathlib import Path
P={13:Q(1,2**25),19:Q(2**12,5**19*3**6),21:Q(1,3**9*2**33),
   22:Q(2,5**22),28:Q(5**12,3**28*2**52),30:Q(2**9,5**30*3**9)}
def need(condition):
    if not condition:raise ArithmeticError('check failed')
def shape(n,t):
    out=[]
    def block(x,y,w,h,s,k):
        out.extend((x+i*s,y+j*s,s,k) for j in range(h) for i in range(w))
    if n==13:
        a,b,c,d,e,f=sides(t)
        block(0,0,1,1,a,'A');block(a,0,3,1,b,'B')
        block(0,a,2,1,c,'C');block(0,a+c,1,1,d,'D')
        block(2*c,b,2,2,e,'E');block(d,b+2*e,2,1,f,'F')
    else:
        m=math.isqrt(n);h=(n-m*m+1)//2
        j=h+(n==22);i=m+1-j;k=j-1
        a=t;b=(1-i*a)/j
        c,d=((1-3*a,(1-3*b)/2) if n==22 else ((1-k*a)/i,a))
        for y,count in [(False,1),(True,h-1)]:
            block(0,(1-count*a) if y else 0,i,count,a,'A')
            block(i*a,(1-count*b) if y else 0,j,count,b,'B')
        block(0,a,i,m-h,c,'C')
        block(1-k*d,b,k,m+1-h,d,'D' if n==22 else 'A')
    need(len(out)==n)
    for x,y,s,k in out:need(s>0 and 0<=x<=1-s and 0<=y<=1-s)
    for (x,y,s,_),(u,v,b,_) in itertools.combinations(out,2):
        need(x+s<=u or u+b<=x or y+s<=v or v+b<=y)
    return out
def sides(t):return [Q(5,2)-9*t,3*t-Q(1,2),Q(1,2)-t,10*t-2,t,Q(3,2)-5*t]
def bounds(n):
    m=math.isqrt(n)
    return (Q(244,1000),Q(1,4)) if n==13 else (Q(1,m+1),Q(1,m))
def slope(n,t):
    l,r=bounds(n)
    return sum((v[2]-u[2])/((r-l)*w[2]) for u,v,w in zip(shape(n,l),shape(n,r),shape(n,t)))
def pack(rows):
    k=math.lcm(*(Q(x).denominator for r in rows for x in r[:3]))
    need(k<2**50)
    return dict(unit=k,squares=[[int(k*x),int(k*y),int(k*s),tag] for x,y,s,tag in rows])
def proof():
    l,r=Q(24579197756129,10**14),Q(24579197756130,10**14)
    need(slope(13,l)>0>slope(13,r))
    a,b,c,d,e,f=zip(sides(l),sides(r))
    # Interval lower bounds on all five weights, using monotonicity of 1/x.
    low=3/max(b)+2/max(d)-2/min(a)-2/min(f)
    high=3/min(b)+2/min(d)-2/max(a)-2/max(f)
    ml=(1/max(a)-high)/2;mh=(1/min(a)-low)/2
    need(min(low,ml,1/max(b)-high,1/max(d)-2*mh,(1/max(c)-mh)/2)>0)
    need(math.prod(min(x)**k for x,k in zip((a,b,c,d,e,f),(1,3,2,1,4,2)))>Q(1,32735000))
    # Each of the five target chain signatures has sum 1 for the full interval.
    for z in bounds(13):
        a,b,c,d,e,f=sides(z)
        need(a+3*b==a+c+d==2*c+2*e==b+2*e+f==d+2*f==1)
    need(13**13==302875106592253)
def main():
    proof()
    doc={}
    for n,p in P.items():
        left,right=bounds(n);l,r=left,right
        pairs=list(zip(shape(n,left),shape(n,right)))
        def orders(a,b):
            x,y,s,_=a;u,v,w,_=b
            return (x+s<=u,u+w<=x,y+s<=v,v+w<=y)
        for (a,b),(c,d) in itertools.combinations(pairs,2):
            need(any(u and v for u,v in zip(orders(a,c),orders(b,d))))
        need(slope(n,l)>0>slope(n,r))
        for _ in range(44):
            t=(l+r)/2
            if slope(n,t)>0:l=t
            else:r=t
        root=Q(round(t*10**12),10**12)
        rows=shape(n,root)
        gain=math.prod(w[2] for w in rows)/p
        need(gain>1)
        print(n,str(root),f'{100*float(gain-1):.9f}%')
        doc[n]=dict(source=[str(p.numerator),str(p.denominator)],t=str(root),
             left=pack(shape(n,left)),right=pack(shape(n,right)),sample=pack(rows))
    Path('data.json').write_text(json.dumps(doc,indent=1)+'\n',encoding='utf8')
if __name__=='__main__':main()
