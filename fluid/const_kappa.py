# Constant hedging rate kappa. w(x)=1-beta((1-kappa)x-x^2/2)=(beta/2)(X-x)(Y-x);
# nu(x)=exp(-beta kappa int_0^x ds/w)=[Y(X-x)/(X(Y-x))]^(2kappa/(Y-X)).  Need x nu(y)+y nu(x)+2kappa<1 on [0,X]^2.
import numpy as np
from scipy.optimize import minimize_scalar
def data(b,k):
    disc=(1-k)**2-2/b
    if disc<=0: return None
    s=disc**.5; return (1-k-s,1-k+s)
def margin(b,k,N=1500):
    r=data(b,k)
    if r is None: return -9
    X,Y=r; x=np.linspace(0,X,N+1); nu=(Y*(X-x)/(X*(Y-x)))**(2*k/(Y-X)); return 1-2*k-(np.outer(x,nu)+np.outer(nu,x)).max()
def bmin(k):
    lo,hi=2,2.66
    if margin(hi,k)<=0: return 3
    for _ in range(40):
        m=(lo+hi)/2
        if margin(m,k)>0: hi=m
        else: lo=m
    return hi
ks=np.linspace(.01,.16,31); v=[bmin(k) for k in ks]; i=int(np.argmin(v)); r=minimize_scalar(bmin,bounds=(ks[max(0,i-1)],ks[min(30,i+1)]),method='bounded',options=dict(xatol=1e-6))
b=r.fun;k=r.x; print('optimum kappa=%.5f beta=%.5f c=%.5f roots'%(k,b,b**.5),data(b,k))
for b,k in [(2.41,.08),(2.42,.08),(2.45,.08),(2.5,.08),(2.5,.1),(2.4025,.08)]: print(b,b**.5,k,'margin',margin(b,k),data(b,k))
