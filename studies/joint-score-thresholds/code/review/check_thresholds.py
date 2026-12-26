# Second review: recomputes the joint thresholds from the matched forecasts with a floating-point LP (HiGHS), and tests Theorem 1 on random constructions. Written from the definitions.
import json,csv,itertools,sys,collections,random
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
def share(a,u):  # rows: rivals, columns: symmetric band pairs; least lam in [0,1] with sum w a >= (1-lam) u
    k,d=a.shape
    s=linprog(np.r_[np.zeros(d),1],A_ub=np.c_[-a,-u],b_ub=-u,A_eq=[np.r_[np.ones(d),-1]],b_eq=[0],bounds=[(0,None)]*d+[(0,1)],method='highs')
    return s.fun if s.status==0 else np.inf
def cols(p,y,m=20):  # average loss in every band by direct integration of the elementary score, then symmetrised
    e=np.linspace(0,1,m+1);o=[]
    for a,b in zip(e[:-1],e[1:]):
        c=np.clip(p,a,b);o.append(np.where(y==0,(c*c-a*a),((1-c)**2-(1-b)**2))/(b-a))
    S=np.array(o);return ((S+S[::-1])/2)[:m//2].mean(1)
R=list(csv.DictReader(open('../matched.csv',encoding='utf-8-sig')))
G=collections.defaultdict(list)
for r in R:
    if r['kept']=='True' and not any(json.loads(r['imputed'])):G[r['sector'],r['day']].append((int(r['y']),[float(q) for q in json.loads(r['p'])]))
N='ADGOX'
for key,L in sorted(G.items(),reverse=True):
    y=np.array([q[0] for q in L]);P=np.array([q[1] for q in L]);B=((P-y[:,None])**2).mean(0);l=int(B.argmin());S=np.array([cols(P[:,i],y) for i in range(5)]);riv=[i for i in range(5) if i!=l]
    f=lambda I:share(np.array([S[l]-S[i] for i in I]),np.array([B[i]-B[l] for i in I]))
    one=sorted((f([i]),N[i]) for i in riv);two=min((f(I),''.join(N[i] for i in I)) for I in itertools.combinations(riv,2))
    print(key,len(L),'lead',N[l],'one %s %.2f%%'%(one[0][1],100*one[0][0]),'second %.2f%%'%(100*one[1][0]),'joint %s %.2f%%'%(two[1],100*two[0]),'band mean = Brier',np.allclose(S.mean(1),B))
rnd=random.Random(1);bad=0;n=0
for _ in range(400):
    k=rnd.randint(2,5);d=rnd.randint(k+1,k+4);r=rnd.randint(5,90)/100;beta=rnd.choice([None,1.0,r+(1-r)*rnd.random(),r]);dl=r/(1-r);h=-dl/2 if beta is None else dl*(1-beta)/beta
    A=np.full((k,d),-(d*dl+k*h)/(d-k));A[:,:k]=1;A[range(k),range(k)]=k*h-(k-1);u=np.full(k,dl)
    ok=np.allclose(A.mean(1),-dl) and all(abs(share(A[list(I)],u[list(I)])-r)<1e-7 for m in range(1,k) for I in itertools.combinations(range(k),m))
    t=share(A,u);ok&=(t==np.inf) if beta is None else abs(t-beta)<1e-7;bad+=not ok;n+=1
print('Theorem 1 constructions',n,'failures',bad)
