from bounded import *
from decimal import Decimal as D,localcontext
def dec(x):return D(x.numerator)/D(x.denominator)
def refine(u):
 f,A=system(u[:27],u[27:])
 m=[[dec(x) for x in row]+[dec(b)] for row,b in zip(A,f)]
 for i in range(53):
    j=max(range(i,53),key=lambda j:abs(m[j][i]))
    m[i],m[j]=m[j],m[i]
    m[i]=[x/m[i][i] for x in m[i]]
    for j in range(53):
        if j!=i and m[j][i]:m[j]=[x-m[j][i]*y for x,y in zip(m[j],m[i])]
 return [Q((dec(a)-r[-1]).quantize(D('1e-250'))) for a,r in zip(u,m)]
with localcontext() as ctx:
 ctx.prec=272
 u=seed
 for _ in range(5):u=refine(u)
 for name,seq in [('precision.txt',[format(dec(x),'f') for x in u]),('digits.txt',['0.%0210d'%int(x*10**210) for x in u[:27]+[prod(u[2:27:3])]])]:
    with open(name,'x') as f:f.write('\n'.join(seq)+'\n')
