from dual import *
import numpy as np
from scipy.optimize import linprog
cases=json.loads(Path('triangles.json').read_text('utf8'))['cases']
cert={}
for n in (5,6,12):
 c=cases[n-5]
 rows,L=rowset(c)
 A=np.array([[float(x) for x in a]for a,b in rows.values()])
 b=np.array([float(b) for a,b in rows.values()])
 g=np.zeros(3*n);g[2::3]=[1/float(l) for l in L]
 res=linprog(-g,A_ub=A,b_ub=b,bounds=(None,None),method='highs',options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10})
 print('LP',n,-res.fun-n)
 z=np.array([[sum([a,b*3**0.5])/c['D'] for a,b in t[0]]+[float(l)] for t,l in zip(c['vertices'],L)]).flatten()
 active=np.abs(A@z-b)<1e-10
 from scipy.optimize import nnls
 from scipy.linalg import null_space
 B=A[active].T
 pos=np.arange(3*n)%3!=2
 v=nnls(B,g)[0];chosen=v>1e-6
 B=B[:,chosen];K=null_space(B[pos])
 w=K@np.linalg.lstsq(B[~pos]@K,g[~pos],rcond=None)[0]
 print('res',max(abs((B@w-g)[~pos])),min(w),max(abs((B@w)[pos])))
 data={k:round(y*10**16) for k,y in zip(np.array(list(rows))[active][chosen],w) if y>0}
 cert[n]=data
 print(list(data))
 try:proof(c,data)
 except ValueError as ex:print(ex)
Path('weights.json').write_text(json.dumps(cert,indent=2),'utf8')
