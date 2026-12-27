# Random n-atom minimisation of s(y)/z in Lemma 'static' of D_proof.tex (must stay >1; expected 1.2348).
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(int(__import__('sys').argv[1]))
s=lambda y:y+np.expm1(-y) if y>1e-3 else y*y/2-y**3/6+y**4/24
def chi(p,a):
    return min(1.,2*a/(a+p+np.sqrt(p*p+2*a*p)))
def f(v,n,full=False):
    # a,kappa,b sum to 1 (softmax)
    q=np.exp(v[:3]-v[:3].max());q/=q.sum();a,k,b=q
    rho=np.exp(v[3:3+n]-v[3:3+n].max());rho/=rho.sum()
    gam=b/(1+np.exp(v[3+n:3+2*n]));p=b-gam
    ch=np.array([chi(x,a) for x in p])
    C=np.zeros((n,n));iu=np.triu_indices(n);C[iu]=1/(1+np.exp(-v[3+2*n:]));C=np.maximum(C,C.T)
    R=np.outer(rho,rho)
    C=np.where(ch[:,None]+ch[None,:]>1,C,0)
    w=a*a*(R*C).sum(); g=2*a*(rho*gam).sum()
    if g>k*k: return 1+(g-k*k) if not full else None
    if k<1e-9: return 1.
    if w+g>k*k:
        C=C*(k*k-g)/w; w=k*k-g
    z=a*a*(R*C*(ch[:,None]+ch[None,:]-1)).sum()
    if z<=1e-300: return 1.
    y=2*a*k+g+w+z
    r=s(y)/z
    if full: return dict(a=a,k=k,b=b,rho=rho,p=p/a,chi=ch,C=C,w=w,z=z,y=y,ratio=r)
    return -1/(r)   # want ratio>1 always => value > -1
best=0
for it in range(400):
    n=rng.integers(1,4)
    v=rng.normal(size=3+2*n+n*(n+1)//2)*2.5
    for _ in range(3):
        o=minimize(f,v,args=(n,),method='Nelder-Mead',options=dict(maxiter=4000,xatol=1e-7,fatol=1e-10));v=o.x
    if o.fun<best-1e-6: best=o.fun;print(it,n,'min s(y)/z =',-1/best,f(v,n,True),flush=True)
