"""Rigorous interval check (outward-rounded with a safety factor) of E>0 in Case III, independent of the pen-and-paper chain,
and floating point check of each link of the chain on a grid."""
import numpy as np
t0=np.sqrt(.6); up=lambda x:x+1e-13*(1+abs(x)); dn=lambda x:x-1e-13*(1+abs(x))
# E/d with d=sqrt(2c). All pieces monotone in (c,u) boxes:  l=2c+(1-2c)u^2 increasing in c and u; tau increasing in c; Gamma decreasing in tau
def Elow(cl,ch,ul,uh):
    f=lambda c:4*c/(4+c*c)
    tl,th=dn(f(cl)),up(f(ch)); Gl=dn(1-1.25*th); ll=dn(2*cl+(1-2*cl)*ul*ul); lh=up(2*ch+(1-2*ch)*uh*uh)
    sl,sh=dn(np.sqrt(np.maximum(ll,0))),up(np.sqrt(lh))
    # A^2=2tau-tau^2(5/2-l): increasing in tau (tau<1/2) and in l
    A2=lambda t,l:2*t-t*t*(2.5-l)
    Al=dn(np.sqrt(np.maximum(dn(A2(tl,ll)),0)))
    return dn((1-up(t0*uh*sh))*Al)+dn(ul*(Gl+tl*ll))-up(t0*sh)      # 1-t0 u s>0 always
def run(c0,c1,eps):
    boxes=[(c0,c1,0.,1.)]; n=0; 
    B=np.array(boxes)
    for depth in range(60):
        lo=Elow(*B.T); n+=len(B); B=B[lo<=0]
        if len(B)==0: return True,n,depth
        cl,ch,ul,uh=B.T; wide=((ch-cl)/ch>(uh-ul))
        a=B.copy(); b=B.copy(); m=(cl+ch)/2; a[wide,1]=m[wide]; b[wide,0]=m[wide]; m=(ul+uh)/2; a[~wide,3]=m[~wide]; b[~wide,2]=m[~wide]
        B=np.vstack([a,b])
        if len(B)>4e6: return False,n,depth
    return False,n,60
print("interval proof of E>0 on c in [1e-4,1/2], u in [0,1]:",run(1e-4,.5,0))
# chain on a grid, incl. tiny c
c=np.concatenate([np.geomspace(1e-9,.01,400),np.linspace(.01,.5,1500)])[:,None]; u=np.linspace(0,1,1501)[None,:]
tau=4*c/(4+c*c); G=1-1.25*tau; d=np.sqrt(2*c); l=d*d+(1-d*d)*u*u; sl=np.sqrt(l); A=np.sqrt(tau**2*l+2*tau*G)
E=(1-t0*u*sl)*A+u*(G+tau*l)-t0*sl; B=G+tau*l-t0*A*sl-t0*(1-d)
print("min E/d = %.5f, min (A-t0 d)/d = %.5f, min B = %.5f, min [E-(A-t0d)-uB] = %.2e"%((E/d).min(),((A-t0*d)/d).min(),B.min(),(E-(A-t0*d)-u*B).min()))
Bl=np.where(t0*np.sqrt(2*tau-1.5*tau**2)>=2*tau,1-t0-tau/4,.7-1.025*tau-t0+t0*np.sqrt(2*tau)); print("min (B - claimed lower bound) = %.5f, min claimed = %.5f"%((B-Bl).min(),Bl.min()))
# direct random check of (III) in the scaled variables k>=sqrt(rho^2+2j), rho<=tau theta
rng=np.random.default_rng(1); N=4000000; c=.5*rng.random(N)**rng.choice([1,3],N); h=rng.random(N)**rng.choice([1,3],N); tau=4*c/(4+c*c); G=1-1.25*tau
th=np.sqrt(h*(2*c+(1-2*c)*h)); rho=tau*th*rng.random(N)**.3; j=tau*G*h; k=np.sqrt(rho**2+2*j)*(1+rng.exponential(.1,N)*(rng.random(N)<.5))
print("random (III): min of (tau k+j+rho^2)/(rho(k+1)) = %.5f  (needs >= %.5f)"%(((tau*k+j+rho**2)/(rho*(k+1))).min(),t0))
