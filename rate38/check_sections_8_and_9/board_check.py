# Deterministic (non-probabilistic) steps of Section 8 on real positions of the game. Written by an AI agent.
# Random/greedy/star Maker; Breaker answers threats, random free claims, some extra claims. Checks clocks, strip bound, (K3),
# the inclusions in `threats`, (M3), (M4), the fast bound for tau, and Lemma `sthr`(b) with a strip error.
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
INF=10**9
def game(n,q,mode,extra):
    O=~np.eye(n,dtype=bool); N=np.zeros((n,n),bool); cT=np.full((n,n),INF); kind=np.zeros((n,n),int); g=np.zeros((n,n))
    clock=[];t=0;OS=[]
    star=0
    while True:
        lam=N.sum(1)/q; clock.append(t/(n*q)+lam+(n-1-O.sum(1))/n)
        if lam.max()>1 : break
        iu=np.argwhere(np.triu(O))
        if len(iu)==0: break
        if mode=='rand': a,b=iu[rng.integers(len(iu))]
        elif mode=='star':
            c=np.flatnonzero(O[star])
            while len(c)==0 or N[star].sum()>=q:
                star=(star+1)%n; c=np.flatnonzero(O[star])
                if not O.any(): break
            a,b=star,c[rng.integers(len(c))]
        else:
            idx=iu[rng.integers(len(iu),size=60)]
            sc=[(N[a]&O[b]).sum()+(N[b]&O[a]).sum() for a,b in idx]; a,b=idx[int(np.argmax(sc))]
        th=[(b,k) for k in np.flatnonzero(N[a]&O[b])]+[(a,k) for k in np.flatnonzero(N[b]&O[a])]
        f=q-len(th)
        if f<=0: break
        def close(x,y,kd,gg=0):
            O[x,y]=O[y,x]=False; cT[x,y]=cT[y,x]=t; kind[x,y]=kind[y,x]=kd; g[x,y]=g[y,x]=gg
        close(a,b,1); N[a,b]=N[b,a]=True
        for x,y in th: close(x,y,2)
        iu=np.argwhere(np.triu(O)); 
        if len(iu)<f+extra: break
        ch=iu[rng.choice(len(iu),f+extra,replace=False)]
        for r,(x,y) in enumerate(ch):
            if r<f: close(x,y,3,n/(q*f))
            else: close(x,y,4)
        t+=1
    return cT,kind,g,np.array(clock)
viol={}
def ck(name,val):
    viol[name]=min(viol.get(name,9e9),float(val))
def test(n,q,mode,extra,R):
    cT,kind,g,ck_=game(n,q,mode,extra); Tn=len(ck_)-1
    if Tn<5: return
    R1=3*R; b=np.arange(R1+1)/R
    ck('clock step >= 1/nq',(np.diff(ck_,axis=0)-1/(n*q)).min()+1e-12)
    ck('clock <= 5/2 + few',2.5+1.0/n-ck_.max())
    C1=2.0 # regular: g<=C1
    reg=(kind==3)&(g<=C1); Dt=np.where(reg,g,0.)
    cell=lambda c:max(1,int(np.ceil(c*R-1e-12)))
    def clk(x): # clock of x at the closing turn of each pair
        return np.where(cT[x]<INF,ck_[np.minimum(cT[x],Tn),x],9.)
    CX=np.array([clk(x) for x in range(n)])
    for x in rng.integers(n,size=10):
        for _ in range(10):
            a_,b_=np.sort(rng.uniform(-.1,2.6,2)); cnt=((CX[x]>a_)&(CX[x]<=b_)&(cT[x]<INF)).sum()
            ck('strip',b_-a_+4*q/n-cnt/n)
    s=int(rng.integers(0,Tn+1)); s2=int(rng.integers(s,Tn+1))
    tau=lambda x,i,s_:0 if i==0 else np.flatnonzero(ck_[:s_+1,x]<=b[i]+1e-12).max()/(n*q)
    TA=np.array([[tau(x,i,s) for i in range(R1+1)] for x in range(n)])
    ck('tau step <= 2/R',2/R-np.diff(TA,axis=1).max())
    ce=np.array([[cell(CX[x,y]) if cT[x,y]<INF else 0 for y in range(n)] for x in range(n)])
    for x,y in np.argwhere(reg&(cT<s2)):
        i,j=ce[x,y],ce[y,x]
        ck('K3',min(TA[y,j]+1/R-TA[x,i-1],TA[x,i]+1/R-TA[y,j-1]))
    Dle=lambda x,i,s_:np.where((cT[x]<s_)&(CX[x]<=b[i]+1e-12),Dt[x],0.) if i>0 else np.zeros(n)
    def H(x,i,s_):
        r=~((cT[x]<s_)&(CX[x]<=b[i]+1e-12)); r[x]=False; return r
    Tt=lambda x,T:np.where(cT[x]<T,Dt[x],0.)
    op=lambda x,T:(cT[x]>=T)&(np.arange(n)!=x)
    st=C1*(1/R+4*q/n)
    for x in rng.integers(n,size=6):
        for y in np.flatnonzero(reg[x]&(cT[x]<s2)):
            T=cT[x,y]; i,j=ce[x,y],ce[y,x]; m=min(T,s)
            ck('thr first',(Dle(x,i,s2)*H(y,j,s)).mean()+(st if T<s else 0)-(op(y,m)*Tt(x,T)).mean()+1e-12)
            ck('thr second',(H(x,i,s2)*Dle(y,j,s)).mean()+st-(op(x,T)*Tt(y,m)).mean()+1e-12)
            ck('hits: D^{<=j-1}<=D_T',(Tt(y,m)-Dle(y,j-1,s)).min()+1e-12)
            ck('hits: H^i<=O_T',(op(x,T).astype(int)-H(x,i,s2)).min())
        for i in range(1,R1+1):
            tx=int(round(tau(x,i,s2)*n*q)); tp=min(tx,s)
            Hi=H(x,i,s2); ck('M4: H^i=1 => open at t_x',(op(x,tx).astype(int)-Hi).min())
            ck('M4: t_x\' = nq tau^s',-abs(tp-TA[x,i]*n*q)+1e-6)
            for y in range(n):
                jj=max(j for j in range(R1+1) if TA[y,j]<=TA[x,i]+5/R+1e-12)
                qq=(Dle(x,i,s2)*Dle(y,jj,s)).mean(); q0=(Tt(x,tx)*Tt(y,tp)).mean()
                late=((cT[y]>=tp)&(cT[y]<=tp+5*n*q/R)&reg[y]).sum(); at=((cT[x]==tx)&reg[x]).sum()
                ck('M4: q\' - q <= d\'',C1**2*(late+at)/n-(qq-q0)+1e-12)
    # sthr(b): upper bound with cells of x at time t* = s2
    for x in rng.integers(n,size=6):
        t=int(rng.integers(s,s2+1)); i=cell(ck_[t,x])
        ck('sthr: D_t<=D^{<=i}',(Dle(x,i,s2)-Tt(x,t)).min()+1e-12)
        ck('sthr: O_t<=H^i + strip',1/R+4*q/n-(op(x,t)&~H(x,i,s2)).mean())
        ck('sthr: tau^s(i)=s/nq',-abs(TA[x,i]*n*q-s)+1e-6)
N_=int(sys.argv[2]) if len(sys.argv)>2 else 12
for k in range(N_):
    n=int(rng.integers(40,110)); q=int(np.ceil(np.sqrt(rng.uniform(2,2.6)*n)))
    test(n,q,['rand','star','greedy'][k%3],int(rng.integers(0,3)),int(rng.integers(1,5)))
for k,v in viol.items(): print('%-32s min slack %+.3e %s'%(k,v,'ok' if v>=0 else 'VIOLATED'))
