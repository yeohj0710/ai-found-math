"""Rational verification of the global maximum. Python 3.10+, no packages."""
from bounded import *
d=Q('.000145')
def certify():
 assert min(r0)-d>Q('.14') and min(mu0)>Q('.072')>480*d
 for i,u,b in product(range(9),range(2),range(2)):
    if (i,u,b) not in walls:assert abs(xy(i)[u]-b)-r0[i]>2*d
 for i,j in edges:
    if (i,j) not in active:assert dist2(i,j)>(r0[i]+r0[j]+5*d)**2
 assert max(sum(i in e for e in active) for i in range(9))<=5
 F,J=system(z0,mu0)
 assert max(map(abs,F))<Q('1e-14')
 A=[row[27:] for row in J[:27]];H=[row[:27] for row in J[:27]]
 L=mul(inv(mul(tr(A),A)),tr(A))
 assert inf(L)<20 and mul(L,A)==unit(26) and inf(mul(L,H))<434
 assert 2*Q('.14')**(-3)<730
 assert 400*d<1 and (20*Q('1e-14')+434*d+20*365*d*d)/(1-400*d)<480*d
 V=inv(J)
 for r,t,b in [(V[:27],0,Q('.321')),(V[:27],27,25),(V[27:],0,21),(V[27:],27,977)]:
    assert inf([v[t:t+27] for v in r])<b
 a=730*d+10*480*d+20*d*480;b=12*d
 assert max(Q('.321')*a+25*b,(21*a+977*b)/480)<Q('.8')
 assert max(Q('.321')+25,Q(21+977,480))<26
 assert Q(26,10**14)+Q('.8')*d<d
 p=[0,7,4,8,2,5,6,1,3]
 assert [p[j] for j in p]==list(range(9))
 assert all(abs(z0[3*i+k]-z0[3*j+(1-k if k<2 else k)])<Q('1e-13') for i,j in enumerate(p) for k in range(3))
 assert all(xy(i+1)[0]-xy(i)[0]>2*d for i in range(8))
 assert all(xy(p[i+1])[1]-xy(p[i])[1]>2*d for i in range(8))
 assert r0[0]+2*d<min(r0[1:]) and max(xy(0))+d<Q('.15')
 print('Jacobian and multiplier bounds passed')
def precision():
 u=list(map(Q,(home/'precision.txt').read_text().split()))
 assert len(u)==53 and max(abs(x-y) for x,y in zip(seed,u))<Q('1e-12')
 f=system(u[:27],u[27:])[0]
 assert max(map(abs,f))<Q('1e-235')
 e=Q('1e-232')
 assert 26*Q('1e-235')/(1-Q('.8'))<e
 def digits(l,h):
    t=int(l*10**210);assert t==int(h*10**210)
    return '0.%0210d'%t
 lines=[digits(a-e,a+e) for a in u[:27]]
 lines.append(digits(prod(x-e for x in u[2:27:3]),prod(x+e for x in u[2:27:3])))
 assert lines==(home/'digits.txt').read_text().splitlines()
 print("Certified 210 decimal places for all coordinates, radii and product.")
 print(lines[-1][:62])
if __name__=='__main__':
 certify()
 precision()
 o=Reader();o.run()
 assert (o.count,o.depth,len(o.close))==(242606,193,33)
 assert o.worst<Q('1.0089181425e-7')
 error=max(locate(r) for r in o.close)
 assert error<d
 print("Maximum localization error below 0.000145. All checks passed.")
