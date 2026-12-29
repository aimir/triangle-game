# Pointwise estimates in the proof of Proposition 8, tested on random points for all 38 rows of the table (floating point; the proofs were checked by hand)
import numpy as np
rng=np.random.default_rng(0); N=200000
L=lambda g: np.where(g>0,-g*np.log(np.maximum(g,1e-300)),0)
rows=[]
for l in open('../../paper/check/table.txt'):
    v=[float(t) for t in l.split()]
    if v: rows+= [v[1:8],v[8:15]]
w1=w2=w3=w4=1e9
for i,(K,om,al,a1,ga,ell,z) in enumerate(rows):
    gp=rows[i^1][4]                                  # gamma of the other row
    g=rng.random(N)**rng.choice([1,3,8]); eta=np.exp(rng.uniform(-12,3,N)); gh=g/(1+eta)
    Nf=lambda t:1-t-ga*L(t)
    w1=min(w1,((1+ga/np.e)*np.minimum(eta,1)-(Nf(gh)-Nf(g))).min())      # cost (c2)
    sg=al-om-ell/6**.5; t=rng.random(N); h=t*(1-t)/2; rho=h+(1-h)*rng.random(N); V=rng.exponential(1,N)
    T=((K-al)*t*(1-t)-Nf(g)+2*a1*(1-g)*np.maximum(1-t-rho,0)-2*sg*np.maximum(rho-1+t,0))/(2*np.maximum(rho,1e-12))-gp*V/(2*np.maximum(rho,1e-12))
    w2=min(w2,(K-al-T).min())                                             # integrand over dr is <= K-alpha
    # the bracket of T is nondecreasing in g (replacement of f by f+eps)
    dg=rng.random(N)*(1-g); br=lambda u:-Nf(u)+2*a1*(1-u)*np.maximum(1-t-rho,0)
    w3=min(w3,(br(g+dg)-br(g)).min())
    # Step 2 for any g: 2 sigma d >= 2 a1(1-g)(C-(1-t-rho)^+)+2 sigma (rho-1+t)^+,  d=C-(1-t-rho)>=0
    d=rng.random(N); C=d+(1-t-rho); m=C>=0
    w4=min(w4,(2*sg*d-2*a1*(1-g)*(C-np.maximum(1-t-rho,0))-2*sg*np.maximum(rho-1+t,0))[m].min())
print('smallest slack: (c2) %.2e, integrand<=K-alpha %.2e, monotone bracket %.2e, Step 2 %.2e (all should be >= -1e-12)'%(w1,w2,w3,w4))
# remark after Definition 4: g <= e^-th + z  =>  g (th+ln g)^+ <= 2 z (1+th)
th=rng.exponential(3,10**6); zz=np.exp(rng.uniform(-15,1,10**6)); g=np.minimum(1,np.exp(-th)+zz)*rng.random(10**6)**.1
print('remark on (R4_e): smallest slack %.2e'%(2*zz*(1+th)-g*np.maximum(0,th+np.log(g))).min())
