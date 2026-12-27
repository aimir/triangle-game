import numpy as np
from fam import *
for p in ([.1,.1,.05,.05,.25,.52,.52,.9],[.1,.1,.05,.05,.25,.52,.52,.6],[.05,.05,.03,.03,.3,.52,.52,.6],[.1,.1,.1,.1,.2,.52,.52,.7]):
  for k,s2,sub in ((4,6,1),(6,12,3)):
    M,m,tau,tg=v1(p,k=k,s2=s2,sub=sub)
    for beta in (2.0,2.01):
        z,r=value(M,m,tau,beta,tg,cut=-1)
        print(p,k,s2,sub,beta,'xB',np.round(M.levels(m,tau)[-1].sum(1)[2:4],2),{q:round(v,4) for q,v in r.items() if len(q)==1 or v<1e-3 or q[0]%3==0})
