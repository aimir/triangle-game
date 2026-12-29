# (i) one-step inequality Phi_{t+1}-Phi_t <= phi (m_{t+1}-m_t) of Theorem cal with adversarial data (this is much sharper than (one))
import numpy as np, time
rng=np.random.default_rng(5)
worst=-9; cnt=0; t0=time.time(); neg=0
while time.time()-t0<35:
    N=int(rng.integers(6,60)); m=int(rng.integers(1,8)); phi=float(rng.integers(2,40)); f=int(rng.integers(0,min(phi,N-2)))
    c=rng.choice([1/40,1/60,1/400],m); lam=rng.random(m)*2; s=c/phi
    F=rng.choice([-1,1,0.3,-.3,0],(m,N)) if rng.random()<.6 else rng.uniform(-1,1,(m,N))
    G=(s*lam)@F; mt=G.min()
    # Maker's pair: adversary takes the pair with the smallest or a random G ; f_t free claims with the smallest G among the rest
    e=int(np.argmin(G)) if rng.random()<.5 else int(rng.integers(N))
    rest=np.array([k for k in range(N) if k!=e]); thr=rng.choice(rest,int(rng.integers(0,max(1,N-1-f))),replace=False) if N-1-f>1 and rng.random()<.5 else np.array([],int)
    rest=np.setdiff1d(rest,thr); ch=rest[np.argsort(G[rest])[:f]]; op=np.setdiff1d(rest,ch)
    if len(op)==0: continue
    D=F[:,ch].sum(1)-f*F[:,e]; a=np.abs(F[:,ch]).sum(1)+f*np.abs(F[:,e])
    # adversarial move of the tests
    r=rng.random(); F2=F.copy()
    if r<.4: F2=np.clip(F-rng.random((m,1))*2*(rng.random((m,N))<.5),-1,1)
    elif r<.7: F2=-np.ones((m,N))*rng.random((m,1))
    rho=np.maximum(0,F[:,op]-F2[:,op]).max(1)
    u=s*D-23*c*s*a-2*c*rho; lam2=lam*np.exp(u); G2=(s*lam2)@F2
    lhs=lam2.sum()-lam.sum(); rhs=phi*(G2[op].min()-mt); cnt+=1
    worst=max(worst,(lhs-rhs)/lam.sum())
print('one-step: trials',cnt,'max (lhs-rhs)/Phi =',worst,'(must be <=0)')
# (ii) algebra of Prop pair: identity for the first two products, bounds for dQ^2 and the third product
mx=[0,0,0]; idn=0
for _ in range(400):
    n=int(rng.integers(8,40)); q=int(np.ceil(np.sqrt(2.05*n))); beta=q*q/n; f=int(rng.integers(1,q+1)); gT=n/(q*f); C0=max(gT,n/q)
    E=np.zeros((n,n)); prs=[(i,j) for i in range(n) for j in range(i+1,n)]; perm=rng.permutation(len(prs)); old=[prs[k] for k in perm[:len(prs)//2]]; new=[prs[k] for k in perm[len(prs)//2:len(prs)//2+f]]
    for (i,j) in old:
        g=rng.uniform(1/beta,C0); E[i,j]=beta/2*g*(rng.random()<.8); E[j,i]=beta/2*g*(rng.random()<.8)
    dE=np.zeros((n,n))
    for (i,j) in new: dE[i,j]=beta/2*gT*(rng.random()<.8); dE[j,i]=beta/2*gT*(rng.random()<.8)
    w=rng.random((n,n)); w=w+w.T; O=np.ones((n,n))-np.eye(n)
    for (i,j) in old: O[i,j]=O[j,i]=0
    d12=2/q**2*(dE@E.T+E@dE.T); d3=2/q**2*dE@dE.T
    left=(np.triu(w*O,1)*d12).sum(); cp=(O*w)@E; right=2/q**2*(dE*cp).sum(); idn=max(idn,abs(left-right)/max(1e-12,abs(right)))
    main=gT/n*sum(cp[i,j]+cp[j,i] for (i,j) in new); mx[0]=max(mx[0],right/main if main>0 else 0)
    mx[1]=max(mx[1],((d12+d3)**2).sum()/C0**2); mx[2]=max(mx[2],d3.sum())
print('pair: identity error',idn,' first two/(g_T/n sum c\') max',mx[0],' sum dQ^2/C0^2 max',mx[1],' third product max',mx[2])
