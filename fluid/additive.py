# Find min beta=q^2/n such that some g:[0,1]->[0,1], g(0)=0, g(1)=1 satisfies
#   g'(x)+g'(y) <= beta*(1 - y(1-g(x)) - x(1-g(y)))   whenever g(x)+g(y)<1
# (successive LPs in the slopes s=g', trust region damping)
import numpy as np, sys
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def run(N,iters=60,seed=0,verbose=False):
    h=1/N; x=(np.arange(N)+.5)*h; I,J=np.triu_indices(N)
    rng=np.random.default_rng(seed); s=np.maximum(.05,2*(1-x)+.2*rng.normal(size=N)); s/=s.sum()*h
    best=(9,None); lam=.5
    for it in range(iters):
        g=np.concatenate([[0],np.cumsum(s)*h]); gl=g[:-1]          # value at left end of cell (conservative)
        R=1-x[J]*(1-gl[I])-x[I]*(1-gl[J])
        act=(gl[I]+gl[J]<1-1e-9)
        # beta actually needed by this g
        with np.errstate(divide='ignore',invalid='ignore'): need=np.where(act,np.where(R>1e-9,(s[I]+s[J])/R,1e9),0)
        b=need.max()
        if b<best[0]: best=(b,s.copy())
        i,j=I[act],J[act]; m=len(i); r=R[act]
        A=coo_matrix((np.concatenate([np.ones(2*m),-r]),(np.concatenate([np.arange(m)]*3),np.concatenate([i,j,np.full(m,N)]))),shape=(m,N+1)).tocsr()
        res=linprog(np.r_[np.zeros(N),1],A_ub=A,b_ub=np.zeros(m),A_eq=[np.r_[np.full(N,h),0]],b_eq=[1],bounds=[(0,None)]*(N+1),method='highs')
        if res.status!=0: break
        lam=.5 if it<20 else .2
        s=(1-lam)*s+lam*res.x[:N]
    return best
if __name__=="__main__":
    N=int(sys.argv[1]);
    for sd in range(3):
        b,s=run(N,seed=sd); print(N,sd,'beta=%.4f c=%.4f'%(b,b**.5)); 
    g=np.cumsum(s)/N; print(np.round(s[::max(1,N//20)],3)); print(np.round(g[::max(1,N//20)],3))
