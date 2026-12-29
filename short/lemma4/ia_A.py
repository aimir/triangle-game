# Region A check: F(t,s,th,y) = (phi(N)-Y)/z^2 > 0, phi(N)=N^2+4N^3/3,
# z = s*zA(t), zA=min(3t/4,1-t), Q = th*z, y in [0,1].
import numpy as np, sys, time
from iv import *
def F(t,s,th,y,regime):
    D=1-t
    if regime==1:
        K2=1+t*0.25; K=isqrt(K2); z=0.75*s*t
        den=3*s*(K+1); num=(1-y)*D
        gain=I(dn(np.maximum(num.lo,0)/up(den.hi)),np.inf)  # = (1-y)(K-1)D/z >= num.lo/den.hi
        cst=-(t*0.125)                    # -(K^2-1)/2
    else:
        K2=I(1.0); K=I(1.0)
        zA=imin(0.75*t,1-t); z=s*zA
        gain=I(0.0); cst=I(0.0)
    Q=th*z
    R=isqrt(D.sq()-Q.sq())
    nu=t+K2*th.sq()*z*0.5-(K2-1)*z*0.5+y*(D-z*(1+th)*0.5)
    rat=z/(D+R)
    # z/(D+R) <= s*zA/D <= s since zA <= D (regime 2) ; in regime 1 z<=3t/4<=D as t<=4/7
    rat=I(np.maximum(rat.lo,0),np.minimum(rat.hi,s.hi))
    val=nu.sq()+(4.0/3.0)*z*nu*nu.sq()-(1-y)*K*th.sq()*rat+cst+K2*th.sq()*0.5-y*(1+th)*0.5
    lo=val.lo
    if regime==1:
        g=gain.lo
        g=np.where(np.isnan(g),0.0,g)   # 0 is always a valid lower bound
        lo=dn(lo+g)
    return lo
CERT=[]
def run(t0,t1,regime,cap=6e6,verbose=False,collect=False):
    n=6; g=np.linspace(0,1,n+1); T=np.linspace(t0,t1,n+1)
    B=np.array([(T[i],T[i+1],g[j],g[j+1],g[k],g[k+1],g[l],g[l+1]) for i in range(n) for j in range(n) for k in range(n) for l in range(n)])
    done=0; it=0; t_start=time.time()
    while len(B)>0:
        ivs=[I(B[:,2*d],B[:,2*d+1]) for d in range(4)]
        v=F(*ivs,regime)
        ok=v>0; done+=ok.sum()
        if collect: CERT.append(B[ok])
        B=B[~ok]
        if len(B)==0: break
        w=np.stack([(B[:,1]-B[:,0])*4,(B[:,3]-B[:,2]),(B[:,5]-B[:,4]),(B[:,7]-B[:,6])],1)
        d=np.argmax(w,1); newB=[]
        for dim in range(4):
            S=B[d==dim]
            if len(S)==0: continue
            m=(S[:,2*dim]+S[:,2*dim+1])/2
            a=S.copy(); b=S.copy(); a[:,2*dim+1]=m; b[:,2*dim]=m; newB+=[a,b]
        B=np.concatenate(newB); it+=1
        if verbose: print(it,len(B),done,'%.1fs'%(time.time()-t_start)); sys.stdout.flush()
        if len(B)>cap: return False,done,B
    return True,done,B
if __name__=='__main__':
    t0=float(sys.argv[1]); t1=float(sys.argv[2]); reg=int(sys.argv[3])
    ok,done,B=run(t0,t1,reg)
    print(ok,done,'' if ok else B[:3])
