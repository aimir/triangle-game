"""Steps 1-3 of the tie proposition at an EXACT tie, as pure implications. Random block data: n consecutive time blocks of lengths dt (any order),
v and symmetric C constant on blocks; v is scaled so that min_e 2int ev/(int e)^2 = 1, e = the minimising threshold set, f=1-e (often large).
x_r is set to its largest value allowed by (row), 1-sqrt(int(1-C)2v), and sigma is then forced by (v). Checks Step1, Step2, (A), (B)."""
import numpy as np, sys
rng=np.random.default_rng(5); mn={}; hit=0; T=300000; big=0
def note(k,v): mn[k]=min(mn.get(k,9.),v)
for _ in range(T):
    n=int(rng.integers(1,9)); x=rng.random(); dt=rng.dirichlet([rng.choice([.4,1,4])]*n)*x
    v=rng.random(n)**rng.choice([.3,1,3]); v=np.where(rng.random(n)<.4,v+2*rng.random(),v)
    C=rng.beta(.3,.3,(n,n)); C=np.triu(C); C=C+np.triu(C,1).T
    if rng.random()<.3: C=np.round(C)
    o=np.argsort(v); a=np.cumsum(dt[o]); r=2*np.cumsum((v*dt)[o])/a**2
    # inside a block the ratio 2V/a^2 is not minimal except at block ends (V affine, checked by hand): use the block ends
    k=np.argmin(r); v=v/r[k]; e=np.zeros(n); e[o[:k+1]]=1; f=1-e; a=(e*dt).sum(); b=(f*dt).sum(); kap=1-x
    Y=C@(e*dt); P=(1-C)@(f*dt); g=C@(f*dt); w=(e*dt)@Y; eg=(e*g)@dt
    note("Step1",(a-v[e>0]).min())
    root=np.sqrt((1-C)@(2*v*dt)); chi=np.minimum(1,2*a/(a+P+np.sqrt(P*P+2*a*P))); note("Step2",(root-(a+P-Y*chi)).min())
    xr=1-root; low=np.tril(1-C,-1)@dt+.5*np.diag(1-C)*dt; sig=v-1+xr+low; z=2*(e*sig)@dt; y=2*(e*xr)@dt
    note("(A)",2*(e*Y*chi)@dt-w-z); note("(B)",y-(2*a*kap+2*eg+w+z)); hit+=(chi[e>0].min()<.999); big+=b>a/4
print("samples %d, with chi<1 somewhere on e: %d, with b>a/4: %d; minima (should be >= -1e-14):"%(T,hit,big)); print(mn)
