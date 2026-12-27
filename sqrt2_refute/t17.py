import numpy as np,sys,time
import tree
from tree import *
for LS in (0,1,2):
  tree.LSETS=LS
  for k in (1,4,8):
   r=[]
   for p in (.03,.1,.3):
    for c in (.1,.3,.8):
     w=np.array([2*(1-(j+.5)/k*c) for j in range(k)]);m=np.r_[p,(1-p)*w/w.sum()];u=np.full(k,p*c/k);t0=time.time()
     B=Tree(1+k,[[(0,1+j,j)] for j in range(k)],[max(2,12//k)]*k,None,1);tree.TOL=min(1e-4,1e-3*p*c*c);V=B.solve(m,u,2.)
     r.append((p,c,round(float(V[0]),2)))
   print('LSETS',LS,'k',k,r,round(time.time()-t0,1),flush=True)
