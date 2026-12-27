import numpy as np,time
from tree import *
m=np.array([0.021,0.111,0.695,0.025,0.083,0.065]);m/=m.sum();u=np.array([.0548,.005,.0052])
ph=[[(2,5,0)],[(1,0,1)],[(2,0,2)]]
for P in (1,3):
  for kap in (.5,.25):
    n=mesh(6,ph[:P],m,u,2.,kap,80);B=Tree(6,ph[:P],n,None,1)
    for tr in (.3,1.,.05):
        t0=time.time();z,x,y,h=B.solve(m,u[:P],2.,iters=60,tr0=tr);print(P,'T',B.T,'tr0',tr,np.round(h,2)[:8],'...',np.round(h[-2:],3),len(h),round(time.time()-t0,1),flush=True)
