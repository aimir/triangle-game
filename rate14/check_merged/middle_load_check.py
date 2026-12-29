# The step (Loads) of upper14.tex, Section 4.6, as the last step of the turn, on small real games; Lemma 12 (a: sizes), (b), (c).
# l, Gamma, Theta are free numbers here; the cap kappa q/8 is not used. Written by an AI agent. Usage: seed runs
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1])); V={}
def ck(name,val):
    a,b=V.get(name,(9e9,0)); V[name]=(min(a,float(val)),b+1)
for trial in range(int(sys.argv[2])):
    n=int(rng.integers(50,110)); q=int(np.ceil(np.sqrt(2.05*n))); ell=int(rng.integers(2,9)); Gam=int(rng.integers(2,12)); Th=int(rng.integers(1,4)); extra=int(rng.integers(0,8))
    O=~np.eye(n,dtype=bool); N=np.zeros((n,n),bool); P=np.zeros((n,n),bool); cnt=np.zeros(n,int); M=0; cup0=np.zeros(n); mx=0; tail=0; star=0
    for t in range(10**6):
        iu=np.argwhere(np.triu(O))
        if len(iu)<5*q or N.sum(1).max()>=q: break
        if trial%2: a,b=iu[rng.integers(len(iu))]
        else:
            while not O[star].any(): star=(star+1)%n
            c=np.flatnonzero(O[star]); a,b=star,int(c[rng.integers(len(c))])
        Ou0=O|P
        def close(x,y): O[x,y]=O[y,x]=False; P[x,y]=P[y,x]=True
        for k in np.flatnonzero(N[a]&O[b]): close(b,k)
        for k in np.flatnonzero(N[b]&O[a]): close(a,k)
        close(a,b); N[a,b]=N[b,a]=True
        iu=np.argwhere(np.triu(O))
        for x,y in iu[rng.choice(len(iu),min(len(iu),q),replace=False)]: close(x,y)
        z=int(rng.integers(n))                                   # other claims, all at one vertex, before (Loads)
        for k in np.flatnonzero(O[z])[:extra]: close(z,k)
        Ls=P.sum(1); cup=np.maximum(Ls-ell,0); M=max(M,np.maximum(cup-cup0,0).sum())
        S=[x for x in np.argsort(-Ls,kind='stable')[:Gam] if Ls[x]>=ell]
        cup0=cup.astype(float); cup0[S]=0; ck('cup bound (M/Gamma)(ln n+2)',(M/Gam)*(np.log(n)+2)-cup0.max())
        sets={x:[] for x in S}; new=[]; own={}
        for x in S:
            Q=P[x].copy()
            for r in range(3):
                sets[x].append(Q.copy()); c=[k for k in np.flatnonzero(O[x]) if (N[k]&Q).sum()>=Th]
                for k in c: O[x,k]=O[k,x]=False; new.append((x,k))
                Q=np.zeros(n,bool); Q[c]=True
            own[x]=Q
        base=P.sum(1); tail=max([tail]+[int(own[x].sum()) for x in S])
        for x in S: P[x]=own[x]; cnt[x]+=1; base[x]=own[x].sum()
        for x,k in new: P[k,x]=True
        ck('other vertices add at most Gamma to a load',Gam-(P.sum(1)-base).max()); ck('size: load <= l + cup + Gamma + own third set',(ell+np.where(np.isin(np.arange(n),S),0,cup0)+Gam+np.array([own[x].sum() if x in own else 0 for x in range(n)])-P.sum(1)).min())
        Ou1=O|P
        for x in range(n):
            D=Ou0[x]&~Ou1[x]
            if x not in own: ck('(b) O^u unchanged if x is not relieved',0-(Ou0[x]^Ou1[x]).sum())
            else:
                ck('(b) lost partners lie in the three sets',0-(D&~(sets[x][0]|sets[x][1]|sets[x][2])).sum())
                for k in np.flatnonzero(O[x]): ck('(b) |N(k) cap lost| <= 3(Theta-1)',3*(Th-1)-(N[k]&D).sum())
                ck('(c) the first set leaves O^u',0-(sets[x][0]&Ou1[x]).sum())
    ck('(c) relieved at most n/l times',n/ell-cnt.max())
for k,(v,c) in V.items(): print('%-52s %7d tests  min slack %+.2e %s'%(k,c,v,'ok' if v>=0 else 'VIOLATED'))
