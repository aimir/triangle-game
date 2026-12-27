import numpy as np,time
from t2 import *
for beta in (2.0,2.02,2.1):
  for k,s2,sub in ((4,6,1),(4,24,4),(8,24,2),(8,48,4),(16,48,2)):
    M,m,tau=v1(.1,.05,.25,.52,k=k,s2=s2,sub=sub);T=M.T;t0=time.time()
    r=[M.solve(m,tau,beta,('T',[(0,1,T,md)]),ret=True) for md in 'CS']
    I=r[0][1];w=I['P'][-1]@np.array(m)
    # where does star slack bind
    print(beta,k,s2,sub,'z',[round(q[0],5) for q in r],round(time.time()-t0,2))
    if k==8 and s2==24:
        for t in range(0,T+1,5):
            x=I['x'][t];W=I['P'][t]@np.array(m); print(t,'x',np.round(x[:6],3),'slack',np.round(beta/2*(1-x[:6])**2-W[:6],4),'P01',round(I['P'][t,0,1],3),'P02',round(I['P'][t,0,2],3))
