"""Numerical sanity check (not a proof) of the core inequality in fluid_claim.tex:
exp(-2 z p) + c(m) z^2 (p-1/(4m))_+^2 > exp(-2 asinh z),  m=max(1,z), c(m)=(1-exp(-2Y))/Y, Y=1+ln(m)/2,  z>0, 0<=p<=1,
and a random test of the integral inequality it comes from, with explicit discrete profiles satisfying (D)."""
import numpy as np
z=np.exp(np.linspace(np.log(1e-4),np.log(1e6),4001))[:,None];p=np.linspace(0,1,2001)[None,:]
m=np.maximum(1,z);Y=1+np.log(m)/2;c=(1-np.exp(-2*Y))/Y
d=np.exp(-2*z*p)+c*z**2*np.maximum(p-1/(4*m),0)**2-np.exp(-2*np.arcsinh(z));r=d/np.minimum(z,1)**2
i=np.unravel_index(np.argmin(r),r.shape);print("grid: min of difference/min(z,1)^2 = %.4g at z=%.3g p=%.3g"%(r[i],z[i[0],0],p[0,i[1]]))
rng=np.random.default_rng(0);worst=9
for _ in range(20000):
    y=rng.uniform(.02,.98);b=1-y*y;L=rng.integers(1,9);n=rng.integers(1,9);w=rng.dirichlet(np.ones(L)*rng.choice([.3,1,5]))*b+1e-12;dt=rng.dirichlet(np.ones(n))*y
    P=rng.exponential(size=(n,L))**rng.choice([.2,1,3])
    if rng.random()<.4:P=np.ones((n,L))*P[:1]
    for t in range(n):
        o=np.argsort(-P[t]);P[t]/=(np.cumsum((P[t]*w)[o])/np.sqrt(np.cumsum(w[o]))).max()
    P*=rng.choice([1,rng.random()]);g=(P*w)@P.T
    K=.5*dt@(1-np.exp(-2*g))@dt;D=dt@P;F=2*y-2*y*y+2*K-(w*(1-np.exp(-2*D))).sum();worst=min(worst,F/(y*(1-y)))
print("random profiles: min F/(y(1-y)) = %.4f (must be > 0)"%worst)
