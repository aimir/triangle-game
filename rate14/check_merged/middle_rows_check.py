# Lemma 17, (lip), and the inclusions used for Proposition 24, case (2), with a base s much earlier than sigma, on positions of real games.
# Written by an AI agent (independent check of upper14.tex). Usage: middle_rows_check.py seed games
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1])); INF=10**9
viol={}; cnt={}
def ck(name,val):
    val=float(val); viol[name]=min(viol.get(name,9e9),val); cnt[name]=cnt.get(name,0)+1
def game(n,q,mode,extra):
    O=~np.eye(n,dtype=bool); N=np.zeros((n,n),bool); cT=np.full((n,n),INF); kind=np.zeros((n,n),int); g=np.zeros((n,n))
    clock=[];t=0;star=0;plays=[]
    while True:
        lam=N.sum(1)/q; clock.append(t/(n*q)+lam+(n-1-O.sum(1))/n)
        if lam.max()>1: break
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
        close(a,b,1); N[a,b]=N[b,a]=True; plays.append((a,b))
        for x,y in th: close(x,y,2)
        iu=np.argwhere(np.triu(O))
        if len(iu)<f+extra: break
        for r,(x,y) in enumerate(iu[rng.choice(len(iu),f+extra,replace=False)]):
            if r<f: close(x,y,3,n/(q*f))
            else: close(x,y,4)
        t+=1
    return cT,kind,g,np.array(clock),plays
notneed=0
def test(n,q,mode,extra,R):
    global notneed
    cT,kind,g,c,plays=game(n,q,mode,extra); Tn=len(c)-1
    if Tn<5: return
    R1=3*R; b=np.arange(R1+1)/R; C1=2.0
    reg=(kind==3)&(g<=C1); cell=lambda z:max(1,int(np.ceil(z*R-1e-12)))
    CX=np.array([np.where(cT[x]<INF,c[np.minimum(cT[x],Tn),x],9.) for x in range(n)])
    ce=np.array([[cell(CX[x,y]) if cT[x,y]<INF else 0 for y in range(n)] for x in range(n)])
    tau=lambda s:np.array([[0]+[np.flatnonzero(c[:s+1,x]<=b[i]+1e-12).max() for i in range(1,R1+1)] for x in range(n)])/(n*q)
    def comp(TA): # comp[x,i-1,y,j-1]
        A=TA[:,:-1][:,:,None,None]<=TA[:,1:][None,None]+1/R+1e-12
        B=(TA[:,:-1][None,None]<=TA[:,1:][:,:,None,None]+1/R+1e-12)
        return A&B
    def reached(s): r=c[s][:,None]>b[:-1][None]+1e-12; r[:,0]=True; return r
    for _ in range(3):
        s,s2=sorted(rng.integers(0,Tn+1,size=2)); T1,T2=tau(s),tau(s2)
        C1_,C2_=comp(T1),comp(T2); r1,r2=reached(s),reached(s2)
        ck('tau^s=min(tau^s2,s/nq)',-np.abs(T1-np.minimum(T2,s/(n*q))).max()+1e-12)
        K1=C1_&r1[:,:,None,None]&r1[None,None]; K2=C2_&r2[:,:,None,None]&r2[None,None]
        ck("K'_s subset K'_s2 (allowed cells)",0-(K1&~K2).sum()); notneed+=int((C1_&~C2_).sum()>0)
        # reached from tau^{t*} only
        ck('reached iff s>nq tau^{t*}(i-1)',0-(reached(s)!=((np.arange(R1)[None]==0)|(s>np.round(tau(Tn)[:,:-1]*n*q)))).sum())
        for x,y in np.argwhere(reg&(cT<s2)): 
            ck('w_s2 in K_s',float(C1_[x,ce[x,y]-1,y,ce[y,x]-1])-1)
            if cT[x,y]<s: ck("w_s in K'_s",float(K1[x,ce[x,y]-1,y,ce[y,x]-1])-1)
        ck('lip',((c[s2]-c[s])-((cT>=s)&(cT<s2)).sum(1)/n).min()+1e-12)
    # sum of all clocks per turn <= 10/q (with the real number of claims)
    ck('sum of clock steps <=10/q',10/q-np.diff(c,axis=0).sum(1).max())
    # S^fr with a base s far back: S_T <= S^fr_T + |N_T(k)-N_s(k)|/q ; the two parts of (thr) for T>=s
    s=int(rng.integers(0,max(1,Tn//2))); r=Tn
    N=lambda x,T:np.isin(np.arange(n),[k for k in range(n) if kind[x,k]==1 and cT[x,k]<T])
    op=lambda x,T:(cT[x]>=T)&(np.arange(n)!=x)
    st=C1*(1/R+4*q/n); Dt=np.where(reg,g,0.); TA=tau(s)
    Dle=lambda x,i,s_:np.where((cT[x]<s_)&(CX[x]<=b[i]+1e-12),Dt[x],0.) if i>0 else np.zeros(n)
    def H(x,i,s_):
        z=~((cT[x]<s_)&(CX[x]<=b[i]+1e-12)); z[x]=False; return z
    for T in rng.integers(s,Tn,size=8):
        x,k=plays[T]
        S=((N(x,T)&op(k,T)).sum()+(N(k,T)&op(x,T)).sum())/q
        Sf=((N(x,T)&op(k,s)).sum()+(N(k,s)&op(x,T)).sum())/q
        ck('S<=S^fr+new plays/q',Sf+(N(k,T)&~N(k,s)).sum()/q-S+1e-12)
    for x in rng.integers(n,size=4):
        for y in np.flatnonzero(reg[x]&(cT[x]<r)&(cT[x]>=s)):
            T=cT[x,y]; i,j=ce[x,y],ce[y,x]
            ck('T>=s: first part',(Dle(x,i,r)*H(y,j,s)).mean()-(op(y,s)*np.where(cT[x]<T,Dt[x],0)).mean()+1e-12)
            ck('T>=s: second part',(H(x,i,r)*Dle(y,j,s)).mean()+st-(op(x,T)*np.where(cT[y]<s,Dt[y],0)).mean()+1e-12)
            ck('T>=s: D_s(k)>=D_s^{<=j-1}(k)',(np.where(cT[y]<s,Dt[y],0)-Dle(y,j-1,s)).min()+1e-12)
for k in range(int(sys.argv[2])):
    n=int(rng.integers(35,80)); q=int(np.ceil(np.sqrt(rng.uniform(2,2.1)*n)))
    test(n,q,['rand','star','greedy'][k%3],int(rng.integers(0,3)),int(rng.integers(1,12)))
for k,v in viol.items(): print('%-38s %7d tests  min slack %+.3e %s'%(k,cnt[k],v,'ok' if v>=0 else 'VIOLATED'))
print('cases in which the cells of K_s are NOT contained in those of K_s2 (so the restriction to reached cells is needed):',notneed)
