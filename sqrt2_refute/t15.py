import numpy as np
import tree
from tree import *
for ideal in (0,1):
 for p in (.03,.1,.3,.5):
  r=[]
  for c in (.01,.03,.1,.3):
    m=np.array([p,1-p]);u=np.array([p*c]);tree.TOL=1e-3*p*c*c/64;B=Tree(2,[[(0,1,0)]],[8],None,ideal);z,x,y,h=B.solve(m,u,2.,tol=1e-3)
    r.append((c,round(float(z),2),round(float(B.Pm(x)[-1,0,0]),2)))
  print('ideal',ideal,'p',p,'(level, z, nu_BB)',r)
