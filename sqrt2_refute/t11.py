import numpy as np,time
from tree import *
for c in (.3,.6,.86):
  for T in (14,28):
    p=.053;u=np.array([p*c]);t0=time.time()
    B1=Tree(2,[[(0,1,0)]],[T],None,1);z1=B1.solve(np.array([p,1-p]),u,2.)[0]
    m=np.r_[p,(1-p)*np.array((.92,.08))];B=Tree(3,[[(0,1,0)]],[T],None,1)
    z,x,y,h=B.solve(m,u,2.,iters=60);g=B.grad(m,u,2.,x,z,y);e=1e-3;fd=(B.solve(m,u*(1+e),2.,x0=x,iters=60,tol=1e-6)[0]-B.solve(m,u*(1-e),2.,x0=x,iters=60,tol=1e-6)[0])/(2*e)
    print(c,T,'one type %.3f'%z1,'split pool',np.round(h,3)[-6:],len(h),'grad',g[-1]*u[0],fd,round(time.time()-t0,1))
