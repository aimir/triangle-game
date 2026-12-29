# Star lemma on a real board. n = smallest n allowed by the condition of the lemma (Gamma possibly scaled, as a control).
# Maker takes the WORST vertex that his rule allows (largest waste+degree with both <= 3*average).
import numpy as np, sys
from math import sqrt, ceil
def run(q,d0,zc,a1,b,breaker,scale=1.0,seed=0,rule="worst"):
    rng=np.random.default_rng(seed)
    # vertices: 0=x, 1..d0 neighbours (1=v0), then outside. P={x}+neighbours. x has no claims yet: Psi=q d0-d0^2/2
    p=d0+1; A0=zc*(zc-1)//2; A1=a1; B=b
    Gam=4000+60*sqrt(A0)+16*A1**(2/3)+36*sqrt(B); Psi=q*d0-d0*d0/2
    n=ceil((q*q+3*q)/2+2-Psi+p+scale*Gam)
    C=np.zeros((n,n),bool)
    def cl(u,v): C[u,v]=True; C[v,u]=True
    Z=np.arange(n-zc,n); 
    if zc: C[np.ix_(Z,Z)]=True; C[Z,Z]=False
    if b: k=min(b,n-p); cl(1,np.arange(n-k,n))
    if a1 and d0>1:
        left=a1
        for v in range(2,d0+1):
            k=min(left,n-p); cl(v,np.arange(n-k,n)); left-=k
    for u in range(1,d0+1): 
        for v in range(u+1,d0+1): cl(u,v)
    N=list(range(1,d0+1)); R=np.zeros(n,bool); R[p:]=True
    waste=C[:,N].sum(1).astype(np.int64); deg=C[:,R].sum(1).astype(np.int64)
    W=G=0; t=0; mx=0
    while True:
        t+=1; idx=np.flatnonzero(R); L=len(idx)
        if L==0: return n,"BREAKER",t,mx,G
        mx=max(mx,W/(.5*(Gam+G)))
        w=waste[idx]; f=deg[idx]; good=idx[(w<=3*w.mean())&(f<=3*f.mean())]
        assert len(good)>L/3
        s=waste[good]+deg[good]; y=good[np.argmax(s)] if rule=="worst" else good[np.argmin(s)]
        d=len(N); thr=[v for v in N if not C[y,v]]
        R[y]=False; deg-=C[:,y]
        if len(thr)>q: return n,"MAKER",t,mx,G
        W+=waste[y]
        for v in thr: cl(y,v)
        N.append(y); waste+=C[:,y]
        free=q-len(thr); ridx=np.flatnonzero(R)
        g=0
        if breaker in("clique","mix") and len(ridx):       # enlarge the closed set inside R
            share=int(free*(.5 if breaker=="clique" else .2)); order=ridx[np.argsort(-deg[ridx])]
            j=0
            while share>0 and j<min(len(order),60):
                r=order[j]; j+=1; o=order[:200]; o=o[(~C[r,o])&(o!=r)][:share]
                if len(o): cl(r,o); deg[o]+=1; deg[r]+=len(o); share-=len(o); g+=len(o)
        if breaker in("join","mix") and len(ridx):          # close pairs between R and N (future waste)
            share=int(free*(.5 if breaker=="join" else .2)); order=ridx[np.argsort(-waste[ridx])]
            j=0
            while share>0 and j<len(order):
                r=order[j]; j+=1; o=[v for v in N if not C[r,v]][:share]
                if o: cl(r,np.array(o)); waste[r]+=len(o); share-=len(o); g+=len(o)
        G+=g; free-=g
        # the rest at x, least useful partners for him (small waste, small degree) first
        o=ridx[np.argsort(waste[ridx]+deg[ridx],kind="stable")][:free]; R[o]=False; deg-=C[:,o].sum(1)
        assert W<=.5*(Gam+G)+1e-9 or scale<1
if __name__=="__main__":
    q=int(sys.argv[1])
    for scale in (1.0,.1,.02,0.0):
        for (d0,zc,a1,b) in [(0,0,0,0),(1,120,0,3000),(2,150,2000,3000),(3,200,6000,0),(1,3*q,0,0)]:
            for br in ("plain","clique","join","mix"):
                n,res,t,mx,G=run(q,d0,zc,a1 if d0>1 else 0,b if d0 else 0,br,scale)
                print("scale %.2f q=%d n=%d d0=%d clique=%d A1=%d B=%d %-6s -> %s after %d turns, max W/((Gamma+G)/2)=%.3f, G=%d"%(scale,q,n,d0,zc,a1,b,br,res,t,mx,G),flush=True)
