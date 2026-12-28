# Check of the proof of the calibration theorem: Phi_{t+1}-Phi_t <= q(m_{t+1}-m_t), Phi<=2,
# with moving tests, changing classes, changing f_t and an adversarial Maker.
import numpy as np
r=np.random.default_rng(0); c=1/40; worst=-9; mx=0
for rep in range(20):
    q=int(r.integers(15,60)); E=3000; T=40; ka=c/q; ga=23*c
    F=r.uniform(-1,1,(T,E)); F=np.vstack([F,-F]); wF=np.full(2*T,1/(2*T)); Z=np.zeros(2*T);A=np.zeros(2*T);V=np.zeros(2*T)
    op=np.ones(E,bool)
    lam=wF*np.exp(ka*Z-ga*ka*A-2*c*V); G=ka*lam@F; m=G[op].min(); Phi=lam.sum()
    while op.sum()>4*q:
        other=r.random()<.3
        idx=np.flatnonzero(op); e=idx[[G[idx].argmin(),G[idx].argmax(),int(r.integers(len(idx)))][int(r.integers(3))]]; op[e]=False
        # threats: arbitrary claims
        idx=np.flatnonzero(op); th=r.choice(idx,int(r.integers(0,q//2)),replace=False); op[th]=False
        if not other:
            f=int(r.integers(1,q+1)); idx=np.flatnonzero(op); fr=idx[np.argsort(G[idx])[:f]]; op[fr]=False
            Z+=F[:,fr].sum(1)-f*F[:,e]; A+=abs(F[:,fr]).sum(1)+f*abs(F[:,e])
        else:
            idx=np.flatnonzero(op); op[r.choice(idx,q,replace=False)]=False
        # movement of the tests
        Fn=F.copy(); k=r.integers(T); 
        if r.random()<.5: Fn[k]=np.clip(F[k]+r.uniform(-1,1,E)*r.random(),-1,1)
        if r.random()<.05: Fn[k]=-F[k]
        Fn[T:]=-Fn[:T]; V+=abs(Fn-F)[:,op].max(1); F=Fn
        lam=wF*np.exp(ka*Z-ga*ka*A-2*c*V); G=ka*lam@F; m2=G[op].min(); P2=lam.sum()
        worst=max(worst,(P2-Phi)-q*(m2-m)); Phi,m=P2,m2; mx=max(mx,Phi)
print('max of (Phi_{t+1}-Phi_t)-q(m_{t+1}-m_t) = %.2e (must be <=0), max Phi %.4f'%(worst,mx))
