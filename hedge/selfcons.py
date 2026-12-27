# One-dimensional consistency check at beta = 2 (heuristic).  Host v raised on fresh vertices b: b can spare h=(1-(1-y)^2-A0)_+/2 random claims for v, so
#   -ln nu(y) = int [ (1-A0)/(1-y)^2 - 1 ]_+ dy.
# A vertex u at level x played with such a v (T_u(v)=s=nu x, T_v(u)=t<=min(nu(x) y, 1-s), forced claims at u all on vertices closed to N(u)) needs
#   (1-nu)(1-x) + s(x-s) + a(x) nu x/2 >= t s,   a = -A' = speed at which the reserve is used up.   Consistent if int_0^1 a <= A0.
import numpy as np
def run(A0,full=False):
    y=np.linspace(0,.995,1000);dy=y[1]-y[0]
    r=np.maximum((1-A0)/(1-y)**2-1,0);L=np.concatenate([[0],np.cumsum((r[1:]+r[:-1])/2)*dy]);nu=np.exp(-L)
    a=np.zeros_like(y)
    for i,x in enumerate(y):
        if x==0: continue
        s=nu*x;t=np.minimum(nu[i]*y,1-s);a[i]=max(0,(2*(t*s-(1-nu)*(1-x)-s*(x-s))/(nu*x)).max())
    a[0]=a[1];return a.sum()*dy,y,nu,a
for A0 in [.05,.1,.15,.2,.25,.3,.35,.4,.45,.5,.6,.7,.8,.9]:
    I,y,nu,a=run(A0);f=lambda z,v:np.interp(z,y,v)
    print("A0 %.2f  int a %.3f  nu(.3,.4,.5,.6,.7)= %s  a(.1,.3,.5,.7,.9)= %s"%(A0,I," ".join("%.3f"%f(z,nu) for z in(.3,.4,.5,.6,.7))," ".join("%.2f"%f(z,a) for z in(.1,.3,.5,.7,.9))))
