"""Calibration theorem: simulate the rule with random moving tests; check Phi_t<=1+q*m_t, Phi_t<=2 and (B:one) for every type."""
import numpy as np
rng=np.random.default_rng(3)
def run(N,q,j0,nF,types,maker,move):
    c=1/j0; vs=c/q; ga=23*c
    F=rng.uniform(-1,1,(nF,N)); F=np.vstack([F,-F]); m=2*nF; w=np.full(m,1/m)
    X=np.zeros((types,m)); A=np.zeros((types,m)); V=np.zeros(m); op=np.ones(N,bool); worst=-9; wphi=0; wone=-9
    while True:
        lam=w*np.exp(vs*X-ga*vs*A-2*c*V); G=vs*lam@F
        if op.sum()<3*q+5: break
        for i in range(types):
            wphi=max(wphi,lam[i].sum()); worst=max(worst,lam[i].sum()-1-q*G[i][op].min())
        i=rng.integers(types); f=int(rng.integers(max(1,q//10),q+1)); O=np.flatnonzero(op)
        e=O[np.argmin(G[i][O])] if maker=='min' else (O[np.argmax(G[i][O])] if maker=='max' else rng.choice(O))
        op[e]=False
        th=rng.choice(np.flatnonzero(op),q-f,replace=False); op[th]=False
        O=np.flatnonzero(op); S=O[np.argsort(G[i][O])[:f]]; op[S]=False
        X[i]+=F[:,S].sum(1)-f*F[:,e]; A[i]+=abs(F[:,S]).sum(1)+f*abs(F[:,e])
        oth=rng.choice(np.flatnonzero(op),int(rng.integers(0,q//2)),replace=False); op[oth]=False
        if rng.random()<move[0]:
            D=rng.uniform(-move[1],move[1],(nF,N)); D=np.vstack([D,-D]); F2=np.clip(F+D,-1,1)
            V+=abs(F2-F)[:,op].max(1); F=F2
    for i in range(types): wone=max(wone,(abs(X[i])-(q/c*np.log(2/w)+23*c*A[i]+2*q*V)).max())
    return worst,wphi,wone
for a in [(4000,20,40,30,4),(20000,30,40,10,3),(20000,10,60,100,2)]:
    for mk in ('min','max','rand'):
        for mv in ((0,0),(.2,.3),(1,.02)):
            print(a,mk,mv,'max(Phi-1-q m)=%.2e  max Phi=%.4f  max(|X|-bound)=%.1f'%run(*a,mk,mv))
