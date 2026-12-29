# Algebra of Proposition `rows` (Section 8.6) on random smooth systems. Written by an AI agent.
# Random u in K_s (conditions K1, K3; K2 is measured, not imposed), random tuple v for the row of x.
# Checks: (ord), 2<E',E> <= beta q, (Glow), (chg), (R2_e) with the eta of the text, (R3), (R4), last inequality.
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def run():
    n=int(rng.integers(5,10)); R=int(rng.integers(2,6)); R1=int(rng.integers(3,7)); C1=float(rng.uniform(2,6)); beta=float(rng.uniform(2.0,2.6))
    smax=min(1.0,2*R1/R*.9)
    # tau_a(0)=0, nondecreasing, increments <= 2/R, last value = s/nq for all a
    s=rng.uniform(.3,1)*min(1,1.2*R1/R)
    tau=np.zeros((n,R1+1))
    for a in range(n):
        while True:
            t=np.minimum(np.cumsum(np.r_[0,rng.uniform(0,2/R,R1)]),s)
            if t[-1]>=s-1e-12: break
            t=None
            tau_try=np.r_[0,np.minimum(np.cumsum(rng.uniform(1/R,2/R,R1)),s)]
            t=tau_try
            if t[-1]>=s-1e-12: break
        tau[a]=t
    def compat(a,i,k,j): return tau[a,i-1]<=tau[k,j]+1/R+1e-12 and tau[k,j-1]<=tau[a,i]+1/R+1e-12
    def tuple_(a):
        D=np.zeros((R1+1,R1+1,n)) # indices 1..R1
        for y in range(n):
            for i in range(1,R1+1):
                for j in range(1,R1+1):
                    if compat(a,i,y,j) and rng.random()<.35: D[i,j,y]=rng.exponential()
            t=D[:,:,y].sum()
            if t>0: D[:,:,y]*=rng.uniform(0,C1)/t
        lam=D.sum()/n
        if lam>1.02: D*=1.02/lam
        H=np.ones((R1+1,n))
        for i in range(1,R1+1): H[i]=H[i-1]*np.where(rng.random(n)<.5,1,rng.random(n))
        return D,H
    U=[tuple_(a) for a in range(n)]
    x,yv=0,1
    V=tuple_(x)
    vs1=.03
    h=lambda t:.5*t*(1-t); hb=lambda t:h(min(t,1))
    cumD=lambda D,i,j=None:(D[1:i+1].sum(axis=(0,1)))
    Du=[[cumD(U[a][0],i) for i in range(R1+1)] for a in range(n)] # Du[a][i] = D^{<=i}_u(a,.)
    def quant(a,T):
        D,H=T
        Dc=[cumD(D,i) for i in range(R1+1)]
        lam=[d.mean() for d in Dc]
        S=np.zeros((n,R1+1,R1+1))
        for y in range(n):
            for i in range(1,R1+1):
                for j in range(1,R1+1): S[y,i,j]=(Dc[i]*U[y][1][j]+Du[y][j]*H[i]).mean()
        rho=np.zeros_like(S)
        for y in range(n):
            for i in range(1,R1+1):
                for j in range(1,R1+1): rho[y,i,j]=max(max(1-S[y,i,j],hb(lam[i]))-vs1,0)
        Uv=np.zeros((R1+1,n))
        for i in range(1,R1+1):
            for y in range(n): Uv[i,y]=np.mean([sum(D[i,j,k]*Du[k][j-1][y] for j in range(1,R1+1)) for k in range(n)])
        e=np.zeros((R1+1,n))
        acc=np.zeros(n)
        for i in range(1,R1+1):
            for y in range(n): acc[y]+=sum(rho[y,i,j]*D[i,j,y] for j in range(1,R1+1))+H[i,y]*Uv[i,y]
            e[i]=H[i]-1+beta*acc
        def jj(y,i): return max(j for j in range(R1+1) if tau[y,j]<=tau[a,i]+5/R+1e-12)
        q=np.zeros((R1+1,n))
        for i in range(1,R1+1):
            for y in range(n): q[i,y]=(Dc[i]*Du[y][jj(y,i)]).mean()
        return dict(D=D,H=H,Dc=Dc,lam=lam,S=S,rho=rho,U=Uv,e=e,q=q,jj=jj)
    Q=[quant(a,U[a]) for a in range(n)]; QV=quant(x,V)
    k5=1-1/max(1,max(max(q['lam']) for q in Q+[QV]))
    m=2/(beta*n)  # mass 2/q^2 of a vertex
    br=lambda f:m*f.sum()
    slack={}
    def ck(name,val):  # val>=0 expected
        slack[name]=min(slack.get(name,9e9),val)
    ED=lambda K,j:(1-k5)*beta/2*Du[K][j]
    def row(a,T,Z,i0):
        """list of blocks (K,i,j,t0,t1)"""
        bl=[];t=0
        for i in range(1,i0+1):
            L=[(K,j) for K in range(n) for j in range(1,R1+1) if T[0][i,j,K]>0]
            rng.shuffle(L)
            for K,j in L:
                K=int(K);j=int(j);ln=(1-k5)/n*T[0][i,j,K]; bl.append((K,i,j,t,t+ln)); t+=ln
        return bl,t
    def checkrow(a,T,Z,i0):
        bl,lv=row(a,T,Z,i0)
        ck('level<=1',1-lv+1e-9)
        Dt=np.zeros(n); r=np.zeros(n); hit=np.zeros(n); prev=[]; rr=[]
        rhos=[]
        data=[]
        for K,i,j,t0,t1 in bl:
            E=ED(K,j-1); H=T[1][i]
            G=U[K][1][j].copy()
            for (Z1,E1,l,i1) in prev+[(K,E,j,i)]:
                G[Z1]=min(G[Z1],np.exp(-2*br(E1*E)))
                ck('ord: l-1<=j(Z;j)',Q[K]['jj'](Z1,j)-(l-1))
                ck('2<E,E> <= beta q',beta*Q[K]['q'][j,Z1]-2*br(E1*E)+1e-9)
            low=np.minimum(U[K][1][j],np.exp(-beta*Q[K]['q'][j]))
            ck('G>=min(H,exp(-bq))',(G-low).min()+1e-9)
            ck('G<=H^{j-1}',(U[K][1][j-1]-G).min()+1e-9)
            D0=Dt.copy(); D1=Dt.copy(); D1[K]+=(t1-t0)/m
            ck('D^t>=D^{<=i-1}',(D0-(1-k5)*beta/2*Z['Dc'][i-1]).min()+1e-9)
            for Dm in (D0,D1):
                A=br(Dm*G); C=br(E*H)
                k2a=(Z['Dc'][i]-Z['Dc'][i-1]).mean(); k2k=(Du[K][j]-Du[K][j-1]).mean()
                err=k5*Z['S'][K,i,j]+k2a+k2k+(Z['Dc'][i]*(U[K][1][j]-G)).mean()
                ck('chg',A+C-Z['S'][K,i,j]+err+1e-9)
            tt=np.linspace(t0,t1,5)
            As=[br((Dt+np.eye(n)[K]*(t-t0)/m)*G) for t in tt]
            C=br(E*H)
            rh=[max(1-A_-C,h(t)) for A_,t in zip(As,tt)]
            # rho_t is concave-ish; use the maximum as an upper bound for the integral
            rhos.append((K,i,j,max(rh)))
            r[K]+=2*max(rh)*(t1-t0)/m
            hit+=2*E*H*(t1-t0)
            Dt=D1; prev.append((K,E,j,i))
            vs4=max([0]+[rm-Z['rho'][K_,i_,j_] for K_,i_,j_,rm in rhos])
            eta=np.maximum(Z['e'][1:],0).sum(axis=0)+beta*vs4*Z['Dc'][R1]
            ck('R2_e',(1-r-hit+eta-H).min()+1e-9)
        ck('D at end',-abs(Dt-(1-k5)*beta/2*Z['Dc'][i0]).max()+1e-9)
        return bl,prev,Dt
    for a in range(n): checkrow(a,U[a],Q[a],R1)
    # pair (x with V up to cell i) and (y,u)
    for i in range(1,R1+1):
        if tau[x,i]<s-1e-12: continue
        bl,prev,p=checkrow(x,V,QV,i); bl2,prev2,p2=checkrow(yv,U[yv],Q[yv],R1)
        f2=U[yv][1][R1].copy(); f=V[1][i].copy()
        for (Z1,E1,l,i1) in prev: f2[Z1]=min(f2[Z1],np.exp(-2*br(p2*E1)))
        for (Z1,E1,l,i1) in prev2: f[Z1]=min(f[Z1],np.exp(-2*br(p*E1)))
        ck('f2>=min',(f2-np.minimum(U[yv][1][R1],np.exp(-beta*Q[yv]['q'][R1]))).min()+1e-9)
        ck('f>=min',(f-np.minimum(V[1][i],np.exp(-beta*QV['q'][i]))).min()+1e-9)
        big=(QV['Dc'][i]*U[yv][1][R1]+Du[yv][R1]*V[1][i]).mean()
        err=k5*big+(QV['Dc'][i]*(U[yv][1][R1]-f2)).mean()+(Du[yv][R1]*(V[1][i]-f)).mean()
        ck('final S',br(p*f2)+br(p2*f)-big+err+1e-9)
    return slack
tot={}
for _ in range(int(sys.argv[2]) if len(sys.argv)>2 else 150):
    for k,v in run().items(): tot[k]=min(tot.get(k,9e9),v)
for k,v in tot.items(): print('%-28s min slack %+.3e %s'%(k,v,'ok' if v>=0 else 'VIOLATED'))
