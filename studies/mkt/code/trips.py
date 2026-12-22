"""Optional secondary proof for MKT01. Compile trips.cpp as trips or trips.exe first."""
from verify import check, HERE
import subprocess
import os
if __name__=="__main__":
    for j in range(1,11):
        data=check(1,173,3,j)
        if j==5:
            name='trips.exe' if os.name=='nt' else 'trips'
            subprocess.run([str(HERE/name)],input=data,text=True,check=True)
    print("VERIFIED minimum loaded trips at 173 = 35, using MKT01.sol checked by verify.py")
