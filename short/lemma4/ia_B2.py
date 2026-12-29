# Region B check via cancellation-free form:
# MAC = Lam2(g) + P1 + P2 - min(U1,U2),  g=1-A, Lam2(g)=-log(1-g)-g,
# P1=(K-1)z(2D-(K+1)z) = (K^2-1) z (D-z) - (K-1)^2 z D,  P2=K Q^2 (K - 2z/(D+R)),
# U1=(2z rho - 2 z Om/A)_+, U2=(t^2 (rho/Om - 1/A))_+
import numpy as np, sys, time
from iv import *
def lam_lo(g):  # lower bound of (-log(1-g)-g)/g^2, increasing in g
    g=np.clip(g,0,1-1e-16)
    s=0.5+g/3+g*g/4+g**3/5
    with np.errstate(all='ignore'):
        ex=(-np.log1p(-g)*(1-2**-40)-g*(1+2**-52))/(g*g)*(1-2**-49)
    return np.where(g<0.02,s*(1-2**-49),np.maximum(ex,s*(1-2**-49)))
def km1(t,regime):  # interval for K-1 and K
    if regime==2: return I(0.0),I(1.0)
    K=isqrt(1+t*0.25)
    # K-1 = (t/4)/(K+1)
    return (t*0.25)/(K+1),K
def mac(t,z,q,regime):
    D=1-t; Q=z*q
    k,K=km1(t,regime); K2=K.sq() if regime==1 else I(1.0)
    R=isqrt(D.sq()-Q.sq()); rho=K*R
    Om=D-z*(1+q)*0.5
    k2=(t*0.25) if regime==1 else I(0.0)   # K^2-1
    g=2*z*t+K2*Q.sq()-k2*z.sq()
    A=1-g
    lam=I(lam_lo(np.maximum(g.lo,0)),np.inf)
    L2=I(dn(np.maximum(g.lo,0)**2*lam.lo),np.inf)
    P1=k2*z*(D-z)-k.sq()*z*D
    P2=K*Q.sq()*(K-2*z/(D+R))
    U1=pos(2*z*rho-2*z*Om/A)
    U2=pos(t.sq()*(rho/Om-1/A))
    U=imin(U1,U2)
    return dn(dn(L2.lo+P1.lo)+P2.lo)-U.hi
CERT=[]
def run(t0,t1,regime,maxit=80,cap=4e6,verbose=False,collect=False):
    n=8; g=np.linspace(0,1,n+1); T=np.linspace(t0,t1,n+1)
    B=np.array([(T[i],T[i+1],g[j],g[j+1],g[k],g[k+1]) for i in range(n) for j in range(n) for k in range(n)])
    done=0; it=0; t_start=time.time()
    while len(B)>0 and it<maxit:
        tb=I(B[:,0],B[:,1]); sb=I(B[:,2],B[:,3]); qb=I(B[:,4],B[:,5])
        zl=0.75*tb; zr=1-tb
        zb=zl+sb*(zr-zl); zb=I(np.maximum(zb.lo,dn(0.75*B[:,0])),np.minimum(zb.hi,up(1-B[:,0])))
        v=mac(tb,zb,qb,regime)
        ok=v>0; done+=ok.sum()
        if collect: CERT.append(B[ok])
        B=B[~ok]
        if len(B)==0: break
        w=np.stack([(B[:,1]-B[:,0])/np.maximum(B[:,0],1e-9)*0.5,(B[:,3]-B[:,2]),(B[:,5]-B[:,4])],1)
        d=np.argmax(w,1); newB=[]
        for dim in range(3):
            S=B[d==dim]
            if len(S)==0: continue
            m=(S[:,2*dim]+S[:,2*dim+1])/2
            a=S.copy(); b=S.copy(); a[:,2*dim+1]=m; b[:,2*dim]=m; newB+=[a,b]
        B=np.concatenate(newB); it+=1
        if verbose: print(it,len(B),done,'%.1fs'%(time.time()-t_start)); sys.stdout.flush()
        if len(B)>cap: return False,done,B
    return len(B)==0,done,B
if __name__=='__main__':
    t0=float(sys.argv[1]); t1=float(sys.argv[2]); reg=int(sys.argv[3])
    ok,done,B=run(t0,t1,reg,verbose=False)
    print(ok,done, B[:3] if not ok else '')
