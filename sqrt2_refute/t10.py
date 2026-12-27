import numpy as np,time
from tree import *
p=.053;u=np.array([.0502])
for ideal in (0,1):
  for R in ((1,),(.92,.08)):
    for T in (7,14,28,56,112):
        m=np.r_[p,(1-p)*np.array(R)];B=Tree(len(m),[[(0,1,0)]],[T],None,ideal);t0=time.time();z,x,y,h=B.solve(m,u,2.);g=B.geo(m,u,2.);v=B.true(m,u,2.,x,True);i=np.argsort(-v)[:3]
        print('ideal',ideal,R,T,'z %.4f'%z,'x',np.round(g[7][-1],3),'F_BB %.3f'%(1-g[2][-1][0]),'nu',np.round(x[:B.n0].reshape(-1,B.NP)[-1],3),[(int(B.rt[q]),int(B.ri[q]),int(B.rg[q].sum())) for q in i],round(time.time()-t0,1))
