# Recomputation of the table in Section 5 of robust.tex: smallest (1-S-max h)/max(w,y) allowed by (H1)-(H6) (floating point, grid + refinement)
import numpy as np
from scipy.optimize import minimize
k=1e-3
def ratio(w,y,th,c,prime,extra=0.):
    e2=e4=1e-6*y; e3=e4p=e5=1e-3*y
    D=th*(w*w+e2)                      # Delta in [0,w^2+e2]
    Y=2*y-y*y-e5
    R=Y-(w*w-D)-e2-np.sqrt(28*Y*(D+e4))-e4p
    P=np.maximum(0,(R-e3)/(2*(1+k)))
    P=np.minimum(P,1-w)
    room=(w*w-(0 if prime else 1)*D)+c*w*w+extra
    I=np.minimum(y,np.sqrt(np.maximum(0,room)*2/((1-k)*(1-2*y/3))))
    h=np.maximum(w*(1-w)/2,y*(1-y)/2)
    return (w+P-I-h)/np.maximum(w,y)
def dom(w,y,prime):
    ok=((w<=.01)&(y<=.01))|((y<=.9)&(w<=y/10))
    return ok&(~prime|(w<=5e-6))
rng=np.random.default_rng(1)
for prime in (False,True):
    for c in (0,.25,.5,1):
        lo=1e-7 if prime else 1e-6; hi=5e-6 if prime else .09
        w=np.exp(np.linspace(np.log(lo),np.log(hi),160))[:,None,None]
        s=np.exp(np.linspace(np.log(.25),np.log(1e7),500))[None,:,None]   # y/w
        th=np.linspace(0,1,401)[None,None,:]
        W=np.broadcast_to(w,(160,500,401)); Yy=np.broadcast_to(w*s,(160,500,401)); TH=np.broadcast_to(th,(160,500,401))
        v=np.where((Yy<=.9)&dom(W,Yy,np.array(prime)),ratio(W,np.minimum(Yy,.9),TH,c,prime),9.)
        j=np.unravel_index(v.argmin(),v.shape); b=(W[j],Yy[j],TH[j]); best=v[j]
        for it in range(200000//2000):
            p=np.array(b); q=p*np.exp(rng.normal(size=(2000,3))*[.02,.02,.02]*0.95**it); q[:,2]=np.clip(q[:,2],0,1); q[:,0]=np.clip(q[:,0],lo,hi)
            r=np.where(dom(q[:,0],q[:,1],np.array(prime))&(q[:,1]>=q[:,0]/4),ratio(q[:,0],np.minimum(q[:,1],.9),q[:,2],c,prime),9.)
            if r.min()<best: best=r.min(); b=tuple(q[r.argmin()])
        print("H1'" if prime else "H1 ",'c=%.2f'%c,'min ratio %.4f'%best,'at w=%.3g y/w=%.3f Delta/(w^2+e2)=%.3f'%(b[0],b[1]/b[0],b[2]))
