import numpy as np,sys
import tree
from tree import *
ideal=1
for k in (1,2,4,8):
 for p in (.003,.03):
  r=[]
  for xi in (.01,.1,.3,1.,3.):
    c=xi*p;m=np.r_[p,(1-p)*np.ones(k)/k];u=np.full(k,p*c/k);tree.TOL=1e-3*p*c*c/64/k
    B=Tree(1+k,[[(0,1+j,j)] for j in range(k)],[max(2,8//k)]*k,None,ideal);z,x,y,h=B.solve(m,u,2.,tol=1e-3);v=B.true(m,u,2.,x,True);i=np.argmax(v)
    r.append((xi,round(float(z),2),(int(B.rt[i]),int(B.ri[i]))))
  print('k',k,'p',p,'(level/p, z, (state,type))',r,flush=True)
