import numpy as np,time,sys
from r1 import two
from br import *
# consistency of gradient and speed
S=two(order='AB',k=2,ny=2,nu=2,pb=1);B=Br(S,ideal=int(sys.argv[1]));K=S.K
bm,um,c,R=.1,.05,.25,.1;k=K-5;m=np.array([um,um,bm,bm,R]+[(1-2*um-2*bm-R)/k]*k);u=np.zeros(S.npar)
for p in S.ph:
    for x,y,q in p: u[q]=m[x]*(c/k if x in(2,3) else .52)
for beta in (2.0,2.01):
    t0=time.time();z,x,y,h=B.solve(m,u,beta,verbose=0);print('beta',beta,'T',S.T,'rows',B.N,'z',np.round(h,5),round(time.time()-t0,2))
t0=time.time();g=B.grad(m,u,beta,x,z,y);print('grad time',round(time.time()-t0,2))
for k in (0,2,5,K,K+2,K+4):
    e=1e-3;v=[]
    for q in (1,-1): th=np.r_[m,u];th[k]*=1+q*e;v.append(B.solve(th[:K],th[K:],beta,x0=x,tol=1e-9,iters=30)[0])
    print(k,'fd %.5f'%((v[0]-v[1])/(2*e)),'lagr %.5f'%(g[k]*np.r_[m,u][k]))
