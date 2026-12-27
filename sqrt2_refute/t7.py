import numpy as np,sys
from br import *
ID=int(sys.argv[1])
# one set B of mass p raised by stars on the pool R (R split in k classes used one after another)
for k in (1,4):
  for c in (.3,.6,.9):
    for p in (.003,.01,.03,.1,.2):
        ph=[[(0,1+j,j)] for j in range(k)];S=Sched(1+k,ph,[24//k]*k,[(0,1)]);B=Br(S,ideal=ID)
        w=np.array([2*(1-(j+.5)/k*c) for j in range(k)]);m=np.r_[p,(1-p)*w/w.sum()];u=np.full(k,p*c/k)
        z,x,y,h=B.solve(m,u,2.0);P=S.Pm(x);v=B.true(m,u,2.,x,True);i=np.argsort(-v)[:4]
        print(k,c,p,'z %.4f'%z,"abs slack end %.5f"%(z*p*c*c),'binding(t,i,L)',[(int(B.rt[q]),int(B.ri[q]),''.join(str(int(a)) for a in B.rg[q])) for q in i],'P_BB %.2f P_BR'%P[-1,0,0],np.round(P[-1,0,1:],2),'P_RR %.3f'%P[-1,1,1])
