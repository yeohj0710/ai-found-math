"""Rejection tests for the packing and upper-bound certificates."""
import json
from pathlib import Path
from copy import deepcopy
from verify import certify
from dual import proof
home=Path(__file__).parent
c=json.loads((home/'triangles.json').read_text('utf8'))['cases'][0]
weights=json.loads((home/'weights.json').read_text('utf8'))['5']
def expect(name,operation):
    try:operation()
    except ValueError as e:
        if name not in str(e):raise
        print('Rejected',name)
    else:raise RuntimeError('accepted '+name)
a=deepcopy(c);a['vertices'][1]=a['vertices'][0]
expect('overlap',lambda:certify(a))
b=deepcopy(c);b['vertices'][0][0][0]=[-1,0]
expect('outside',lambda:certify(b))
d=deepcopy(c);d['vertices'][0][0][0][0]+=1
expect('not equilateral',lambda:certify(d))
expect('product interval',lambda:certify(dict(c,lower=c['upper'])))
expect('gap bound',lambda:proof(c,{**weights,'wall 0 1':1}))
