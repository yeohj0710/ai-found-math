from core import *
import numpy as np
a=Reader();a.run()
def case(row):
 upper,g,f,C,linear=row
 M=[];B=[];radius=[];dd=3.2e-5;eps=1e-9
 for i,pair in enumerate(f):
    for u,force in enumerate(pair):
        weight=float(abs(force)/g)
        if weight<1e-6:continue
        v=np.zeros(14);v[2*i+u]=1;M.append(v)
        B.append(float(1-g/C[i] if force>0 else g/C[i]));radius.append(dd*float(g/C[i])+eps/weight)
 for k,(i,j,w,x,y) in enumerate(linear):
    weight=float(w/g)
    if weight<1e-6:continue
    v=np.zeros(14);v[2*j:2*j+2]=[x,y];v[2*i:2*i+2]=[-x,-y];M.append(v)
    value=float(g/C[i]+g/C[j]) if k%3==0 else 0
    B.append(value);radius.append(dd*value+eps/weight)
 A=np.array(M)
 inv=np.linalg.pinv(A/np.array(radius)[:,None])/np.array(radius)[None,:]
 return np.rint(inv*10**10).astype(np.int64).tolist()
import json
with open('inverse.json','x') as f:json.dump([case(row) for row in a.close],f,separators=(',',':'))
