# Stress test of Theorem "cal" (part2_v1.tex, Section 2). Written by an AI agent.
# Random and adversarial instances: pairs e=0..N-1, several types, tests with individual c_F, non-symmetric family,
# tests that jump up and down, pairs closed by "other steps". Checks the inequality (one), Phi<=2 and the one-turn inequality.
import numpy as np
rng=np.random.default_rng(0)
def run(N,q,nF,ntypes,mode,seed):
    rng=np.random.default_rng(seed)
    w=rng.dirichlet(np.ones(nF)); w=np.maximum(w,1e-12); w/=w.sum()
    c=np.minimum(1/40,10**rng.uniform(-3,np.log10(1/40),nF))
    if mode=='maxc': c[:]=1/40
    F=rng.uniform(-1,1,(ntypes,nF,N))
    X=np.zeros((ntypes,nF)); A=np.zeros((ntypes,nF)); V=np.zeros(nF)
    openp=np.ones(N,bool)
    vs=c/q
    worst=-1e9; worstPhi=0; worststep=-1e9
    def lam(i): return w*np.exp(vs*X[i]-23*c*vs*A[i]-2*c*V)
    while True:
        # Maker chooses the pair after looking at everything
        idx=np.flatnonzero(openp)
        if len(idx)<2*q+5: break
        i=rng.integers(ntypes); f=int(rng.integers(1,q+1)) if mode!='maxc' else q
        G=(vs*lam(i))@F[i]
        if mode=='rand': e=rng.choice(idx)
        else: e=idx[np.argmax(G[idx])] if rng.random()<.5 else idx[np.argmin(G[idx])]
        PhiB=[lam(j).sum() for j in range(ntypes)]; mB=[((vs*lam(j))@F[j])[idx].min() for j in range(ntypes)]
        openp[e]=False
        # "threats": some arbitrary pairs are closed first
        idx=np.flatnonzero(openp); k=int(rng.integers(0,q-f+1)); 
        if k: openp[rng.choice(idx,min(k,len(idx)-f),replace=False)]=False
        idx=np.flatnonzero(openp)
        cl=idx[np.argsort(G[idx],kind='stable')[:f]]
        openp[cl]=False
        X[i]+=F[i][:,cl].sum(1)-f*F[i][:,e]
        A[i]+=np.abs(F[i][:,cl]).sum(1)+f*np.abs(F[i][:,e])
        # other claims
        idx=np.flatnonzero(openp); 
        k=int(rng.integers(0,3)); openp[rng.choice(idx,min(k,len(idx)-1),replace=False)]=False
        # tests move: Maker-dependent
        Fn=F.copy()
        r=rng.random()
        if r<.4:
            s=rng.integers(nF,size=max(1,nF//4)); Fn[:,s]=np.clip(Fn[:,s]+rng.normal(0,.4,(ntypes,len(s),N)),-1,1)
        elif r<.5:   # full jump of one test, in the direction that hurts the minimum
            s=rng.integers(nF); Fn[:,s]=-1
        elif r<.6:
            s=rng.integers(nF); Fn[:,s]=1
        o=openp
        V+=np.maximum(F-Fn,0)[:,:,o].max(axis=(0,2))
        F=Fn
        idx=np.flatnonzero(openp)
        for j in range(ntypes):
            l=lam(j); P=l.sum(); m=((vs*l)@F[j])[idx].min()
            worststep=max(worststep,(P-PhiB[j])-q*(m-mB[j])); worstPhi=max(worstPhi,P)
            worst=max(worst,(X[j]-(q/c*np.log(2/w)+23*c*A[j]+2*q*V)).max())
    return worst,worstPhi,worststep
for mode in ['rand','adv','maxc']:
    R=[run(int(rng.integers(200,1500)),int(rng.integers(1,30)),int(rng.integers(1,30)),int(rng.integers(1,4)),mode,s) for s in range(60)]
    print(mode,'max of X-rhs: %.3f (must be <=0); max Phi %.4f (<= %.4f); max one-turn defect %.2e (<=0 up to rounding)'%(max(r[0] for r in R),max(r[1] for r in R),41/39,max(r[2] for r in R)))
