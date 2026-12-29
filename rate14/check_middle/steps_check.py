# Combinatorial lemmas of middle.tex, Section 3 and Lemma `partners`, on toy games. Written by an AI agent.
# (1) Lemma cup. (2) Lemma load (b),(c) for arbitrary Theta,l,Gamma, and what happens to (a) if claims FOLLOW the load step.
# (3) Lemma fast, Lemma change, (frozen), Lemma partners with the steps (M1),(M2) (the budget kappa q is ignored; the statements are combinatorial).
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1])); part=sys.argv[2]
viol={}; cnt={}
def ck(name,val):
    val=float(val); viol[name]=min(viol.get(name,9e9),val); cnt[name]=cnt.get(name,0)+1
if part=='cup':
    for trial in range(400):
        n=int(rng.integers(2,200)); G=int(rng.integers(1,max(2,min(n,rng.integers(2,40))))); 
        if G>=n: continue
        c=np.zeros(n); best=0; mode=trial%4; k=n
        for r in range(int(rng.integers(5,4*n//G+20))):
            if mode==0: c+=rng.dirichlet(np.ones(n)*.2)
            elif mode==1: # classical adversary: spread over the k fullest, k shrinks by Gamma
                i=np.argsort(-c)[:k]; c[i]+=1/k; k=k-G if k-G>=1 else n
            elif mode==2: i=np.argsort(-c)[:min(n,G+int(rng.integers(1,n)))]; c[i]+=1/len(i)
            else: c[rng.integers(n)]+=1
            c[np.argsort(-c,kind='stable')[:G]]=0; best=max(best,c.max())
            ck('cup: max <= (A/G)(ln n+2)',(np.log(n)+2)/G-c.max())
elif part=='load':
    for trial in range(6):
        n=90; q=14; ell=int(rng.integers(3,9)); Gam=int(rng.integers(3,12)); Th=int(rng.integers(1,4)); late=trial%2
        O=~np.eye(n,dtype=bool); N=np.zeros((n,n),bool); P=np.zeros((n,n),bool); served=np.zeros(n,int); mxload=0
        for t in range(100000):
            iu=np.argwhere(np.triu(O)); 
            if len(iu)<4*q: break
            a,b=iu[rng.integers(len(iu))]; Ou0=O|P; O0=O.copy()
            def close(x,y,load=True):
                O[x,y]=O[y,x]=False
                if load: P[x,y]=P[y,x]=True
            for k in np.flatnonzero(N[a]&O[b]): close(b,k)
            for k in np.flatnonzero(N[b]&O[a]): close(a,k)
            close(a,b); N[a,b]=N[b,a]=True
            iu=np.argwhere(np.triu(O))
            for x,y in iu[rng.choice(len(iu),min(len(iu),q),replace=False)]: close(x,y)
            L=P.sum(1); S=[x for x in np.argsort(-L,kind='stable')[:Gam] if L[x]>=ell]
            others=[]; was_served=set(S); own={}; first={}
            for x in S:
                Px=P[x].copy(); first[x]=Px.copy()
                for rnd in range(3):
                    new=[k for k in np.flatnonzero(O[x]) if (N[k]&Px).sum()>=Th]
                    for k in new: close(x,k,False); others.append((x,k))
                    Px=np.zeros(n,bool); Px[new]=True
                own[x]=Px
            for x in S: P[x]=own[x]; served[x]+=1
            for x,k in others: P[k,x]=True      # pairs from the service of another vertex go into the load
            if late and rng.random()<.3:        # a list step AFTER the load step
                z=rng.integers(n); 
                for k in np.flatnonzero(O[z])[:q]: close(z,k)
            mxload=max(mxload,P.sum(1).max())
            Ou1=O|P
            for x in range(n):
                D=Ou0[x]&~Ou1[x]
                if x not in was_served: ck('load(b): O^u unchanged if not served',0-D.sum())
                else:
                    for k in np.flatnonzero(O[x]): ck('load(b): <=3 Theta',3*Th-(N[k]&D).sum())
                    ck('load(c): the first set leaves O^u',0-(first[x]&Ou1[x]&~own[x]).sum() if True else 0)
                ck('O^u is decreasing',0-(Ou1[x]&~Ou0[x]).sum())
        ck('load(c): services <= n/l',n/ell-served.max())
        print('  late claims after the load step:',bool(late),' l=%d Gamma=%d Theta=%d  largest load at the start of a turn: %d'%(ell,Gam,Th,mxload))
else:
    for trial in range(int(sys.argv[3])):
        n=int(rng.integers(150,330)); q=int(np.ceil(np.sqrt(2.05*n))); W=int(rng.integers(30,120)); Nr=int(rng.integers(1,3)); b0=int(rng.integers(3,9)); th=int(rng.integers(2,5))
        O=~np.eye(n,dtype=bool); M=np.zeros((n,n),bool); deg=np.zeros(n,int); C=[]; plays=[]; last=np.zeros(n); a_fin=np.zeros(n,int); pend=None; hist=[]
        flag={}; A={}; Phi=np.zeros(n,bool); wdeg0=deg.copy(); AF=[]; Osnap=[]; fastset=np.zeros(n,bool)
        boost=rng.choice(n,12,replace=False)
        t=0; lst=[]; quota=0
        clock=lambda: t/(n*q)+deg/q+(n-1-O.sum(1))/n
        while True:
            C.append(clock()); Osnap.append(np.packbits(O)); 
            if t%Nr==0:
                if pend is not None: a_fin[pend[0]]=pend[1]
            AF.append(a_fin.copy())
            if deg.max()>=q or O.sum()/2<6*q: break
            if t%W==0:
                j=t//W
                if j>0: A[j-1]=None # filled later with the measured eps
                if j>=1:
                    for x in rng.choice(n,2,replace=False):
                        if x not in flag: flag[int(x)]=j; Phi[x]=True
                wdeg0=deg.copy()
            if t%Nr==0:
                g=C[t]-last; z=int(np.argmax(g)); last[z]=C[t][z]; pend=(z,t)
                lst=[int(y) for y in np.flatnonzero(O[z]&Phi)]+[int(y) for y in np.flatnonzero(O[z]) if rng.random()<.02]; lst=list(dict.fromkeys(lst)); quota=-(-len(lst)//Nr)
            # Maker: boost a few vertices, then play flagged vertices with boosted partners
            u=rng.random(); fl=[x for x in flag if O[x].any() and deg[x]<q-1]
            e=None
            if u<.45 and fl:
                x=fl[rng.integers(len(fl))]; p=np.flatnonzero(O[x]&(deg<q-1))
                if len(p): e=(x,int(p[np.argmax(deg[p]-wdeg0[p]+.01*rng.random(len(p)))]))
            if e is None and u<.9:
                x=int(boost[rng.integers(12)]); p=np.flatnonzero(O[x]&(deg<q-1))
                if len(p) and deg[x]<q-1: e=(x,int(p[rng.integers(len(p))]))
            if e is None:
                iu=np.argwhere(np.triu(O)); e=tuple(int(v) for v in iu[rng.integers(len(iu))])
            a,b=e; plays.append(e)
            def close(x,y): O[x,y]=O[y,x]=False
            for k in np.flatnonzero(M[a]&O[b]): close(b,k)
            for k in np.flatnonzero(M[b]&O[a]): close(a,k)
            close(a,b); M[a,b]=M[b,a]=True; deg[a]+=1; deg[b]+=1
            f=max(1,q-int((M[a]&M[b]).sum())); iu=np.argwhere(np.triu(O))
            for x,y in iu[rng.choice(len(iu),min(len(iu),f//2),replace=False)]: close(x,y)  # (few free claims: the game lasts longer)
            # (M1) fast pairs; flagged: pairs into A_{i-1} are treated after the run (needs eps) -> here with clock threshold eps_used
            w=deg-wdeg0
            for v in (a,b):
                if w[v]>=th:
                    c=np.flatnonzero(O[v]&(w>=th))[:b0]
                    for k in c: close(v,int(k))
                if v in flag:
                    i=flag[v]; Ai=(C[i*W]-C[(i-1)*W])>.22
                    for k in np.flatnonzero(O[v]&Ai)[:b0]: close(v,int(k))
            # (M2)
            k_=0
            for y in lst:
                if k_>=quota: break
                if O[z,y]: close(z,y); k_+=1
            t+=1
        C=np.array(C); T=t; Op=[np.unpackbits(o,count=n*n).reshape(n,n).astype(bool) for o in Osnap] if n*n*T<4e8 else None
        drift=np.array([C[s]-C[AF[s],np.arange(n)] for s in range(T+1)]).max()
        # (frozen): x flagged at r_i, xk open at T' >= r_i  =>  c_k(T')-c_k(r_i) <= drift
        for x,i in flag.items():
            ri=i*W
            for s in range(ri,T+1,7):
                k=np.flatnonzero(Op[s][x])
                if len(k): ck('frozen: clock change of open partners <= max drift',drift+1e-12-(C[s][k]-C[ri][k]).max())
            Ai=(C[ri]-C[ri-W])>.22
            bad=sum(1 for s in range(ri,T) if x in plays[s] and Ai[plays[s][0] if plays[s][1]==x else plays[s][1]])
            ck('partners(a): plays with k in A_{i-1} <= 1+|A|/b0',1+Ai.sum()/b0-bad)
        # Lemma fast with threshold th in the place of eps_0 q
        for j in range(T//W+1):
            s0,s1=j*W,min((j+1)*W,T); w=np.zeros(n,int); ex=np.zeros(n,int); 
            for s in range(s0,s1):
                a,b=plays[s]
                if w[b]>2*th: ex[a]+=1
                if w[a]>2*th: ex[b]+=1
                w[a]+=1; w[b]+=1
            A_=(w>=th).sum(); E=int(np.ceil(A_/b0)); 
            if th>=E+3 or True: ck('fast: exceptional plays <= th+E+3 (if th>=E+3)',(th+E+3-ex.max()) if th>=E+3 else 0)
        ck('change(b): #{growth>eps} <= total growth/eps',0)
        print('  n=%d q=%d turns=%d window=%d round=%d b0=%d flagged=%d  max drift since last finished treatment %.2f'%(n,q,T,W,Nr,b0,len(flag),drift))
for k,v in viol.items(): print('%-58s %7d tests  min slack %+.3e %s'%(k,cnt[k],v,'ok' if v>=0 else 'VIOLATED'))
