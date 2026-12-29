# Theorem cal of fast.tex in a real triangle game on a small board: is (one) ever violated? are the potentials <= 41/39?
# Rule exactly as in the text: per type a potential, free claims = f_t open pairs with the smallest G_t.
import math, random, sys
import numpy as np
def run(seed,n,q,maker,e1=0.01,m=60):
    rng=np.random.default_rng(seed); rnd=random.Random(seed)
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]; N=len(pairs); idx={p:k for k,p in enumerate(pairs)}
    I=np.array([p[0] for p in pairs]); J=np.array([p[1] for p in pairs])
    opn=np.ones(N,bool); adj=np.zeros((n,n),bool)          # Maker graph
    typ=lambda f:int(math.floor(math.log(f)/math.log(1+e1)))+1
    T=set(typ(f) for f in range(1,q+1)); T=sorted(T); ti={t:k for k,t in enumerate(T)}; nt=len(T)
    phi=np.array([(1+e1)**t for t in T])
    base=rng.random((m,N)); sg=rng.choice([-1,1],m); wF=np.full(m,1/m); cF=rng.choice([1/40,1/80,1/200],m)
    deg=np.zeros(n)
    def tests():
        # history dependent tests with values in [-1,1]: moving levels, codegrees, random functions
        A=np.empty((m,N))
        cod=(adj.astype(float)@adj.astype(float))[I,J]
        for f in range(m):
            k=f%4
            if k==0: A[f]=base[f]
            elif k==1: A[f]=(deg[I]/q>base[f,0])*(base[f]>.5)
            elif k==2: A[f]=np.minimum(1,cod/3)*(base[f]>.3)
            else: A[f]=np.minimum(1,deg[J]/q)*base[f]
            A[f]*=sg[f]
        return A
    X=np.zeros((nt,m)); AA=np.zeros((nt,m)); V=np.zeros(m)  # tests do not depend on i here, so V^i = V
    F=tests(); worst=-9; phmax=0; t=0; types=set(); other=max(1,q//6)
    while opn.any():
        op=np.flatnonzero(opn)
        # Maker
        if maker=='random': e=rnd.choice(list(op))
        elif maker=='star':
            c=[k for k in op if 0 in pairs[k] and deg[0]<q]; e=rnd.choice(c) if c else rnd.choice(list(op))
        else:
            S=(adj[I[op]]&~adj[J[op]]).sum(1); e=op[int(np.argmax(deg[I[op]]+deg[J[op]]+rng.random(len(op))))]
        a,b=pairs[e]
        opn[e]=False
        thr=[idx[(min(b,y),max(b,y))] for y in range(n) if adj[a,y] and y!=b and opn[idx[(min(b,y),max(b,y))]]]+[idx[(min(a,y),max(a,y))] for y in range(n) if adj[b,y] and y!=a and opn[idx[(min(a,y),max(a,y))]]]
        f=q-len(thr)
        if f<1: break
        i=ti[typ(f)]
        opn[thr]=False; adj[a,b]=adj[b,a]=True; deg[a]+=1; deg[b]+=1
        op=np.flatnonzero(opn)
        if len(op)<=f+other: break
        L=wF*np.exp(cF/phi[i]*X[i]-23*cF*cF/phi[i]*AA[i]-2*cF*V)
        G=(cF/phi[i]*L)@F[:,op]
        ch=op[np.argsort(G,kind='stable')[:f]]
        X[i]+=F[:,ch].sum(1)-f*F[:,e]; AA[i]+=np.abs(F[:,ch]).sum(1)+f*np.abs(F[:,e]); opn[ch]=False
        op=np.flatnonzero(opn); opn[rng.choice(op,other,replace=False)]=False      # other claims
        op=np.flatnonzero(opn)
        F2=tests(); V+=np.maximum(0,(F[:,op]-F2[:,op]).max(1)); F=F2; types.add(i); t+=1
        bound=phi[:,None]/cF*np.log(2/wF)+23*cF*AA+2*phi[:,None]*V
        worst=max(worst,(X/bound).max())
        PH=(wF*np.exp(cF/phi[:,None]*X-23*cF*cF/phi[:,None]*AA-2*cF*V)).sum(1).max(); phmax=max(phmax,PH)
    return t,len(types),worst,phmax
for mk in ('random','star','greedy'):
    for (n,q) in ((40,12),(60,16),(80,14)):
        r=[run(s,n,q,mk) for s in range(3)]
        print(mk,n,q,'turns',[x[0] for x in r],'types',[x[1] for x in r],'max X/bound %.3f'%max(x[2] for x in r),'max potential %.4f'%max(x[3] for x in r),'(41/39=%.4f)'%(41/39))
