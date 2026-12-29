"""Part I (a), sanity test only (not rigorous): local maximisation of the explicit function M of the appendix for every line and type
combination; compares sup M with y_0."""
import re, numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(1)
T=[[float(x) for x in l.strip().rstrip('\\').split('&')] for l in open('../sqrt2_rate.tex') if re.match(r'^\d+\.\d+&',l.strip())]
def L(g): return np.where(g>0,-g*np.log(np.maximum(g,1e-300)),0)
def half(p,pp,eU,fr,vr,t,typ,eUo,fro,vro,to,typo):
    # own row p, other row pp; eU=e^{-U}, f=fr*e^{-U}, V=vr*U
    K,om,al,a1,ga,l,z=p; gaO=pp[4]
    U=-np.log(eU); f=fr*eU; V=vr*U; g=fro*eUo
    N=1-g-ga*L(g)
    if typ=='A': tau=1/(2*(1-t)); TT=.5*(K-al)*t-tau*N
    else: tau=4.; TT=(K-al)-(4-5*a1)*(1-g)+4*ga*L(g)
    tauo=1/(2*(1-to)) if typo=='A' else 4.
    return al*(1-f)+(eU-f)*TT-om*np.maximum(z*U-7*z*z,0)-l*U-a1*(np.exp(-V)-eU)-ga*V*(eUo-g)*tauo
def M(v,p,pp,ta,tb):
    eU,fr,vr,t,eU2,fr2,vr2,t2=v
    return half(p,pp,eU,fr,vr,t,ta,eU2,fr2,vr2,t2,tb)+half(pp,p,eU2,fr2,vr2,t2,tb,eU,fr,vr,t,ta)
lo=np.array([1e-9,0,0,0]*2); hi=np.array([1,1,1,1-1e-6]*2)
worst=-9
for t in T:
    p,pp=t[1:8],t[8:15]; best=-9
    for ta in 'AB':
        for tb in 'AB':
            X=lo[:,None]+(hi-lo)[:,None]*rng.random((8,200000))
            X[0]=X[0]**rng.choice([1,3,8],200000); X[4]=X[4]**rng.choice([1,3,8],200000)
            m=np.array(M(X,p,pp,ta,tb)); idx=np.argsort(-m)[:12]
            for i in idx:
                r=minimize(lambda v:-float(M(np.clip(v,lo,hi),p,pp,ta,tb)),X[:,i],method='L-BFGS-B',bounds=list(zip(lo,hi)))
                r=minimize(lambda v:-float(M(np.clip(v,lo,hi),p,pp,ta,tb)),r.x,method='Nelder-Mead',options=dict(maxiter=4000,xatol=1e-9,fatol=1e-12))
                best=max(best,-r.fun)
    print('y0=%.5f  sup M found=%.6f  slack=%.2e'%(t[0],best,t[0]-best),flush=True); worst=max(worst,best-t[0])
print('largest sup M - y0:',worst)
