# Model LL of link3.tex with the one-label rule of Proposition "four" (beta>4), equal masses, several Makers.
# Prints the largest S at a playable pair, the smallest slack in the bound of S, and whether a claim ever exceeded the budget.
# Control: beta=3, where the proposition does not apply (budget exceeded; claims are then cut to the budget).
import numpy as np, math
def run(beta,K,Lam,tau,step,maker,seed,T):
    rng=np.random.default_rng(seed); m=1./K; h=step/m
    c=beta/2-0.05*min(1,abs(beta-4)); xi=tau*math.exp(-Lam); th=tau*math.log(1/xi)
    d=np.zeros((K,K)); a=np.ones(K); M=np.zeros(K); x=np.zeros(K)
    cc=c*(1-c*step/(2*tau)); worst=0; slack=9; over=0
    for t in range(T):
        F=np.outer(a,a); np.fill_diagonal(F,0)
        KK=m*d@d; rho=np.maximum(0,1-beta*KK)
        TT=m*d@F; S=TT+TT.T                     # S_ij, k=j left out since F_jj=0
        ok=(rho>0)&(F>=xi); np.fill_diagonal(ok,False)
        if ok.any():
            worst=max(worst,S[ok].max()); B=(a[:,None]+a[None,:]-2*np.outer(a,a)+2*th)/cc; slack=min(slack,(B-S)[ok].min())
        ok&=(x[:,None]+step<=Lam)&(x[None,:]+step<=Lam)
        if not ok.any(): break
        I,J=np.where(np.triu(ok|ok.T))
        if maker=='random': r=rng.integers(len(I))
        elif maker=='greedyS': r=np.argmax(S[I,J]+1e-6*rng.random(len(I)))
        elif maker=='hosts':                    # few cells are raised on the others
            w=np.where((I<K//5)&(J>=K//5),1.,1e-9)*np.exp(8*S[I,J]*rng.random(len(I))); r=np.argmax(w)
        else:                                   # one-step look ahead: raise the final pair as much as possible, noisy
            r=np.argmax(np.maximum(a[I]*x[J],a[J]*x[I])*a[I]*a[J]+0.2*rng.random(len(I)))
        i,j=I[r],J[r]; ai,aj=a[i],a[j]; f=beta*max(0,1-S[i,j])*m*m*h
        d[i,j]+=h; d[j,i]+=h; x[i]+=step; x[j]+=step
        KK=m*d@d; rho=np.maximum(0,1-beta*KK)
        si,sj=c*aj*m*m*h,c*ai*m*m*h
        if si+sj>f*(1+1e-12): over+=1; si,sj=si*f/(si+sj),sj*f/(si+sj)
        M[i]+=step*aj; M[j]+=step*ai
        for u,s in ((i,si),(j,sj)):
            w=m*sum(a[u]*a[k]*rho[u,k] for k in range(K) if k!=u); a[u]*=math.exp(-s/(m*(w+tau)))
    return worst,slack,over,t
for beta in (4.4,3.0):
    for mk in ('random','greedyS','hosts','look'):
        R=[run(beta,K,Lam=6,tau=.004,step=.0003,maker=mk,seed=s,T=60000) for K in (6,12) for s in range(1)]
        print(f"beta {beta} maker {mk:8s} largest S {max(r[0] for r in R):.3f}  slack of the bound {min(r[1] for r in R):+.3f}  steps over budget {sum(r[2] for r in R)}  steps {max(r[3] for r in R)}",flush=True)
