# NUMERICAL sanity checks, no part of a proof.
# (1) debts (aimed.tex, Section 4, part 7): random and greedy demands, prices w that jump when labels change
# (2) jars (Lemma "jars"): greedy filling
import numpy as np
rng=np.random.default_rng(5)
def debts(n,mode,steps):
    beta=2.5; q=np.sqrt(beta*n); mu=1/(n*q); tau=.05; C=4.; eta=.2; vs=min(1,eta/beta); v0=vs*beta*mu; L=5; D=3
    th=min(eta/(C*beta+2*beta**2/tau),1/(2*beta/tau+C))
    cap=(np.log(n)+np.log(6/tau)+D/tau)/(th*q)
    lab=rng.integers(0,L,n); left=np.full(n,D); T=np.zeros((n,L)); mx=0
    share=rng.random((n,L)); 
    for t in range(steps):
        w=np.bincount(lab,minlength=L)/n*share            # open mass of x towards label l
        f=beta*mu*rng.uniform(.3,1); J=int(f/v0); Q=J*v0-eta*mu
        if Q<=0: continue
        a=np.zeros((n,L))
        if mode=='greedy':
            x,l=divmod(int(T.argmax()),L); a[x,l]=1
        elif mode=='cup':   # demand spread evenly over the k fullest (x,l), k shrinks from all to 1 (standard plan against 'serve the largest')
            k=max(1,int(np.ceil(n*L*np.exp(-(t%600)/600*np.log(n*L))))); top=np.argpartition(-T.ravel(),k-1)[:k]; a.ravel()[top]=1
        else: a[rng.integers(n,size=6),rng.integers(L,size=6)]=rng.random(6)
        cost=((w+tau)*a).sum()/n; a*=Q/cost; s=a.sum(1).sum()
        a*=min(1,C/q/max(a.max(),1e-99)); T+=a
        for _ in range(J):
            x,l=divmod(int(T.argmax()),L); p=(w[x,l]+tau)/n; T[x,l]-=min(v0,T[x,l]*p)/p
        mx=max(mx,T.max())
        if rng.random()<.02:
            y=rng.integers(n)
            if left[y]: left[y]-=1; lab[y]=0 if mode=='greedy' else rng.integers(L)
    return mx,cap
for n in (1000,10000):
    for mode in ('random','greedy','cup'):
        m,c=debts(n,mode,3000); print("debts n=%d %s: largest %.4f, bound %.2f"%(n,mode,m,c))
def jars(n,ka,steps):
    q=np.sqrt(2.5*n); y=np.zeros(2*n); mx=0
    S=np.arange(2*n)
    for t in range(steps):
        fill=2*ka*q
        k=max(1,int(np.ceil(2*n*np.exp(-t/steps*np.log(2*n))))); top=np.argpartition(-y,k-1)[:k]  # fill the k fullest jars, k shrinking: cup game plan
        y[top]+=fill/k
        for _ in range(int(np.ceil(3*ka*q))):
            i=y.argmax()
            if y[i]<1: break
            y[i]=0 if rng.random()<.01 else y[i]-1
        mx=max(mx,y.max())
    return mx,20*q*np.log(3*n)
print("jars n=10000: largest %.1f, bound %.0f"%jars(10000,.125,3000))
