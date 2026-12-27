# Strategy "GS potential + uniform hedging".  Levels x=deg_M/q, w(x)=max unclaimed fraction, nu(x)=hedge survival factor.
#  w' = -beta p(x), w(0)=1, w(X)=0 ;  nu' = -beta*kappa*nu/w, nu(0)=1
#  (a) p(x) + x nu(y) + kappa(y) <= 1          for all x,y in [0,X)
#  (c) kappa(x)+kappa(y)+y nu(x)+x nu(y) <= 1  for all x,y in [0,X)
# p(x)=1-x-lam(x);  kappa = min(k(nu), cap), k(nu)=min_x [x(1-nu)+lam(x)]
import numpy as np
from scipy.optimize import minimize
xs=np.linspace(0,1,2001); h=xs[1]
def sim(beta,par,full=False):
    a,b,d,cap=np.abs(par); lam=d+np.maximum(0,a-b*xs); p=np.maximum(0,1-xs-lam)
    c=beta*np.concatenate([[0],np.cumsum((p[1:]+p[:-1])/2)*h]); w=1-c
    if w[-1]>0: return (9,None) if not full else None
    m=int(np.argmax(w<=0)); nu=np.ones(m); kap=np.zeros(m); v=1.0
    for i in range(m):
        k=min(np.min(xs*(1-v)+lam),cap); kap[i]=k; nu[i]=v
        v*=np.exp(-beta*k*h/max(w[i],1e-9))
    x=xs[:m]; f=(kap[:,None]+kap[None,:]+np.outer(x,nu)+np.outer(nu,x)).max()
    return (f,m*h) if not full else (x,w[:m],nu,kap,p[:m],f)
def best(par):
    lo,hi=2,2.7
    if sim(hi,par)[0]>1: return 3+sim(hi,par)[0]
    for _ in range(14):
        mid=(lo+hi)/2
        if sim(mid,par)[0]<=1: hi=mid
        else: lo=mid
    return hi
if __name__=="__main__":
    B=(9,None)
    for s in [(0.1,.5,.01,.1),(0.2,1,.01,.2),(.05,.3,.02,.05),(.1,1,.03,.3)]:
        r=minimize(best,s,method='Nelder-Mead',options=dict(maxfev=90,xatol=1e-4,fatol=1e-5)); print(s,'->',np.round(np.abs(r.x),4),'beta=%.4f c=%.4f X=%.3f'%(r.fun,r.fun**.5,sim(r.fun,r.x)[1] or 0),flush=True)
