import numpy as np,time,sys
from br import *
from r4 import mesh
from r1 import two
ideal=1
def plan(kind,bm,um,c,R,a,k,beta,kap,share=False,rsv=None):
    S0=two(order=kind,k=k,ny=1,nu=1,pb=1,share=share);K=S0.K
    m=np.array([um,um,bm,bm,R]+[(1-2*um-2*bm-R)/k]*k);u=np.zeros(S0.npar)
    for p in S0.ph:
        for x,y,q in p: u[q]=m[x]*(c/k if x in(2,3) else a)
    n=mesh(K,S0.ph,m,u,beta,kap,60);S=Sched(K,S0.ph,n,[(0,1)]);first=min(t for t in range(S.T) if 0 in S.plays[t][0] or 1 in S.plays[t][0])
    return S,m,u,first
if __name__=='__main__':
  beta=2.;t00=time.time()
  for kind in ('BB','AB'):
    for bm,um,c,R in ((.1,.05,.3,.02),(.2,.05,.4,.02),(.15,.1,.2,.05),(.05,.02,.4,.3)):
      S,m,u,t2=plan(kind,bm,um,c,R,.55,2,2.,.6);t0=time.time();B=Br(S,ideal=ideal,weight=1,t2=t2+1)
      z,x,y,h=B.solve(m,u,beta,tol=1e-3);
      if x is None: print(kind,bm,um,c,R,'infeasible');continue
      v=B.true(m,u,beta,x,True);A=S.levels(m,u);P=S.Pm(x);geo=B.geo(m,u,beta);act=sorted({(int(B.ri[q]),''.join(str(int(a)) for a in B.rg[q])) for q in np.where(v>z-1e-3)[0]})
      print(kind,bm,um,c,R,'T',S.T,'t2',t2,'x',np.round(A[-1].sum(1)[:4],2),'z %.3f'%z,'Q(t2) %.3f Q(T) %.3f'%(geo[4][t2+1],geo[4][-1]),'open U1U2 %.2f U1B1 %.2f'%(geo[6][-1,0,1]*P[-1,0,1],geo[6][-1,0,2]*P[-1,0,2]),'bind(i,L)',act[:5],round(time.time()-t0,1),flush=True)
      if time.time()-t00>75: break
