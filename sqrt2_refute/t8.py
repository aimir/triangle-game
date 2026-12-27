import numpy as np,time,sys
from br import *
p=.01;ns=int(sys.argv[1]) if len(sys.argv)>1 else 24
for ideal in (0,1):
  for c in (.3,.8):
    for k in (1,2,4,8,12):
        ph=[[(0,1+j,j)] for j in range(k)];S=Sched(1+k,ph,[max(1,ns//k)]*k,[(0,1)]);B=Br(S,ideal=ideal)
        w=np.array([2*(1-(j+.5)/k*c) for j in range(k)]);m=np.r_[p,(1-p)*w/w.sum()];u=np.full(k,p*c/k);t0=time.time()
        z,x,y,h=B.solve(m,u,2.0,iters=40,tol=1e-4);v=B.true(m,u,2.,x,True);i=np.argsort(-v)[:4];cum=B.geo(m,u,2.)[4]
        print('ideal',ideal,'c',c,'k',k,'T',S.T,'z %.4f'%z,'rel slack at end %.5f'%(z*cum[-1]),len(h),round(time.time()-t0,1),[(int(B.rt[q]),int(B.ri[q]),int(B.rg[q].sum())) for q in i],flush=True)
