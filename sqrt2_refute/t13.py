import numpy as np,time
from tree import *
for p in (.01,.03,.065):
  for c in (.5,.7,.84):
    r=[]
    for y in (.98,.9,.8,.75,.7,.6,.5):
        m=np.array([p,(1-p)*y,(1-p)*(1-y)]);B=Tree(3,[[(0,1,0)]],[14],None,1);zs=[round(float(B.run(m,np.array([p*c]),2.,start=k)[0]),2) for k in (0,1,2)];r.append((y,zs))
    print(p,c,'need 2c-c^2=%.3f'%(2*c-c*c),r,flush=True)
