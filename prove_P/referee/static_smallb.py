"""Lemma 'static' for every c in (1e-6,1): two-level families that saturate each step (atoms with h=0 and h=1, all profitable pairs closed), dense grid.
Also the claimed minimiser, and the elementary claim (E) at its extreme point r=min(kappa,1-kappa)."""
import numpy as np
from fractions import Fraction as F
s=lambda y:y+np.expm1(-y)
def ser(y): return np.where(y<1e-3,y*y/2-y**3/6+y**4/24,s(y))
c=np.concatenate([np.geomspace(1e-6,.05,120),np.linspace(.05,.9999,300)])[:,None,None,None]
k=np.concatenate([np.geomspace(1e-5,.05,40),np.linspace(.05,.99,120)])[None,:,None,None]
h=np.concatenate([np.geomspace(1e-6,.05,40),np.linspace(.05,1,80)])[None,None,:,None]      # fraction of e with g=G (rest g=0)
lam=np.linspace(0,1,21)[None,None,None,1:]                                                  # scaling of C on the profitable pairs
tau=4*c/(4+c*c); a=tau*(1-k); b=1-k-a; G=b-a/4
w0=a*a*(h*h+2*h*(1-h)+(1-h)**2*(c>.5)); z0=a*a*(h*h+2*c*h*(1-h)+(2*c-1)*(1-h)**2*(c>.5)); q=a*G*h
room=k*k-2*q; sc=np.minimum(1,np.maximum(room,0)/w0)*lam; w,z=w0*sc,z0*sc
y=2*a*k+2*q+w+z; R=np.where(z>0,ser(y)/np.where(z>0,z,1),np.inf); i=np.unravel_index(np.argmin(R),R.shape)
print("two-level grid: min s(y)/z = %.5f at c=%.4f kappa=%.4f h=%.4f"%(R[i],c[i[0],0,0,0],k[0,i[1],0,0],h[0,0,i[2],0]))
m=R.min(axis=(1,2,3)); 
for x in (1e-6,1e-4,1e-2,.1,.3,.5,.7,.9): j=np.argmin(abs(c[:,0,0,0]-x)); print("   c=%.2e  min %.4f"%(c[j,0,0,0],m[j]))
y=64/81; print("a=kappa=4/9,b=1/9: s(y)/z = %.6f"%(s(y)/(16/81)))
kk=np.linspace(1e-4,1-1e-4,100001); r=np.minimum(kk,1-kk); P=np.sqrt(.6)+(1-np.sqrt(.6))*kk
print("(E) true min of s(2P0 r)/r^2 at r=min(kappa,1-kappa): %.5f"%(ser(2*P*r)/r**2).min())
