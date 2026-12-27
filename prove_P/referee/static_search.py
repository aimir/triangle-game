"""Search for violations of Lemma 'static': minimise s(y)/z over n-atom data (e_i,g_i,C_ij,a,b,kappa).
For fixed data the worst y is the right side of (B), and s(M+z)/z is decreasing in z on the feasible range, so z = right side of (A)."""
import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
s=lambda y: y+np.expm1(-y)
def chi(p,a): return np.minimum(1.0,2*a/(a+p+np.sqrt(p*p+2*a*p)))
def ratio(a,b,k,e,g,C):                      # batch; e sums to a; returns s(y)/z after scaling C into (Cc)
    ch=chi(b[:,None]-g,a[:,None]); eg=(e*g).sum(1)
    ee=e[:,:,None]*e[:,None,:]
    w=(ee*C).sum((1,2)); room=k*k-2*eg
    lam=np.where(w>0,np.minimum(1,np.maximum(room,0)/np.maximum(w,1e-300)),0); C=C*lam[:,None,None]
    w=(ee*C).sum((1,2)); z=(ee*C*(ch[:,:,None]+ch[:,None,:]-1)).sum((1,2))
    y=2*a*k+2*eg+w+z
    return np.where((z>1e-12)&(room>=0),s(y)/np.maximum(z,1e-300),np.inf),z,y
best=(9,None)
N=200000; tot=0; feas=0
for it in range(60):
    n=int(rng.integers(1,6)); m=N//n**2
    al=rng.choice([.3,1,3]); abk=rng.dirichlet([al,al*rng.choice([.1,1]),al],m); a,b,k=abk.T
    b=np.where(rng.random(m)<.1,0,b); k=1-a-b
    e=rng.dirichlet([rng.choice([.3,1,5])]*n,m)*a[:,None]
    g=rng.beta(.4,.8,(m,n))*b[:,None]*rng.choice([1,.3])
    C=rng.beta(.5,.3,(m,n,n)); C=np.maximum(C,C.transpose(0,2,1))
    # half of the samples: keep only the profitable pairs (chi_s+chi_t>1)
    if it%2:
        ch=chi(b[:,None]-g,a[:,None]); C=C*((ch[:,:,None]+ch[:,None,:]-1)>0)
    R,z,y=ratio(a,b,k,e,g,C); tot+=m; feas+=np.isfinite(R).sum(); i=np.argmin(R)
    if R[i]<best[0]: best=(R[i],(a[i],b[i],k[i],n))
print("random: %d samples, %d with z>0; min s(y)/z = %.6f at a,b,kappa,n="%(tot,feas,best[0]),best[1])
# local optimisation, unconstrained coordinates
def unpack(p,n):
    q=np.exp(p[:3]-p[:3].max()); a,b,k=q/q.sum(); e=np.exp(p[3:3+n]-p[3:3+n].max()); e=e/e.sum()*a
    sg=lambda x:.5*(1+np.sin(x)); g=b*sg(p[3+n:3+2*n]); C=np.zeros((n,n)); iu=np.triu_indices(n); C[iu]=sg(p[3+2*n:]); C=np.maximum(C,C.T)
    return tuple(np.array([v]) for v in (a,b,k,e,g,C))
def f(p,n):
    R,_,_=ratio(*unpack(p,n)); return R[0] if np.isfinite(R[0]) else 50.
res=[]
for tr in range(150):
    n=int(rng.integers(1,5)); d=3+2*n+n*(n+1)//2
    p=rng.normal(0,1.5,d)
    for rep in range(3): r=minimize(f,p,args=(n,),method="Nelder-Mead",options=dict(maxiter=3000,xatol=1e-9,fatol=1e-12,adaptive=True)); p=r.x
    a,b,k,e,g,C=unpack(p,n); res.append((r.fun,n,a[0],b[0],k[0],b[0]/a[0]))
res.sort(); print("optimised, 5 best:"); [print("  %.6f n=%d a=%.4f b=%.4f k=%.4f b/a=%.4f"%x) for x in res[:5]]
# constrained to b/a fixed values so that every case (I, II, III) is searched on its own
print("minimum with b/a prescribed (c = chi(b)):")
def fc(p,n,ba):
    k=1/(1+np.exp(-p[0])); a=(1-k)/(1+ba); b=a*ba; _,_,_,e,g,C=unpack(np.concatenate([[0,0,0],p[1:]]),n)
    R,_,_=ratio(np.array([a]),np.array([b]),np.array([k]),e*3*a,g*3*b,C); return R[0] if np.isfinite(R[0]) else 50.
for c in [1,.99,.9,.75,.6,.5,.499,.4,.3,.2,.1,.05,.02,.005]:
    ba=1/c+c/4-1; bb=(9,)
    for tr in range(12):
        n=int(rng.integers(1,4)); p=rng.normal(0,1.2,1+2*n+n*(n+1)//2)
        for rep in range(2): r=minimize(fc,p,args=(n,ba),method="Nelder-Mead",options=dict(maxiter=2500,xatol=1e-9,fatol=1e-12,adaptive=True)); p=r.x
        k=1/(1+np.exp(-p[0]))
        if r.fun<bb[0]: bb=(r.fun,n,k)
    print("  c=%.3f b/a=%8.4f min s(y)/z=%s"%(c,ba,bb))
