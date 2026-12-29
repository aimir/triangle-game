# Proposition 15 (upper14.tex) on small real games: every deterministic inequality of its proof, turn by turn, in the case of (F3):
# weights pi(x,y)=1[x in X, y in J_x, y!=x], times t_x, "all regular claims are selected". Written by an AI agent.
# Checked: (p1); loss >= selected loss; the growth bounds with explicit constants; sum(delta Q w) = identity with Gain; total balance;
# the integral formula with T_up, T_down; monotonicity of N^sel and Q. The calibration itself is replaced by the measured numbers.
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1])); V={}
def ck(name,val,cnt=1):
    a,b=V.get(name,(9e9,0)); V[name]=(min(a,float(val)),b+cnt)
def game(n,q,mode,extra):
    O=~np.eye(n,dtype=bool); N=np.zeros((n,n),bool); recs=[]; star=0
    while True:
        if N.sum(1).max()>=q: break
        iu=np.argwhere(np.triu(O))
        if len(iu)<3*q: break
        if mode==0: a,b=iu[rng.integers(len(iu))]
        elif mode==1:
            c=np.flatnonzero(O[star])
            while len(c)==0: star=(star+1)%n; c=np.flatnonzero(O[star])
            a,b=star,c[rng.integers(len(c))]
        else:
            idx=iu[rng.integers(len(iu),size=40)]; sc=[(N[a]&O[b]).sum()+(N[b]&O[a]).sum() for a,b in idx]; a,b=idx[int(np.argmax(sc))]
        th=[(b,k) for k in np.flatnonzero(N[a]&O[b])]+[(a,k) for k in np.flatnonzero(N[b]&O[a])]; f=q-len(th)
        if f<1: break
        O0,N0=O.copy(),N.copy()
        O[a,b]=O[b,a]=False; N[a,b]=N[b,a]=True
        for x,y in th: O[x,y]=O[y,x]=False
        iu=np.argwhere(np.triu(O)); ch=iu[rng.choice(len(iu),f+extra,replace=False)]
        for x,y in ch: O[x,y]=O[y,x]=False
        recs.append((O0,N0,(a,b),th,f,[tuple(z) for z in ch[:f]]))
    return recs,O,N
for trial in range(int(sys.argv[2])):
    n=int(rng.integers(20,46)); q=int(np.ceil(np.sqrt(2.05*n))); beta=q*q/n; e1=float(rng.uniform(.001,.02)); ep=8*e1; C1=float(rng.uniform(.7,2.5))
    R,Oe,Ne=game(n,q,trial%3,int(rng.integers(0,2))); Tn=len(R)
    if Tn<4: continue
    pi=(rng.random((n,n))<.5)&(rng.random(n)<.7)[:,None]; np.fill_diagonal(pi,False); pi=pi*1.
    tx=rng.integers(0,Tn+1,size=n); bgsel=C1; gmax=max(n/(q*r[4]) for r in R)
    D=np.zeros((n,n)); Nr=np.zeros((n,n),bool); Os=[r[0] for r in R]+[Oe]; Ds=[D.copy()]; Nrs=[Nr.copy()]; reg=[]
    for r in R:
        g=n/(q*r[4]); rr=g<=C1; reg.append(rr); D=D.copy(); Nr=Nr.copy()
        if rr:
            for x,y in r[5]: D[x,y]=D[y,x]=g
            a,b=r[2]; Nr[a,b]=Nr[b,a]=True
        Ds.append(D); Nrs.append(Nr)
    Q=[beta/2*(d@d.T)/n for d in Ds]; B=max(1.,max(z.max() for z in Q)); Bb=np.exp(2*B); ex=lambda z:np.minimum(np.exp(2*(1-ep)*z),Bb)
    ck('B = (3/2) C_1^2 is large enough (C_1>=1)',1.5*max(C1,1)**2-max(z.max() for z in Q))
    def Ups(T):
        s=0.
        for x in range(n): t=min(T,tx[x]); s+=(pi[x]*Os[t][x]*ex(Q[t][x])).sum()
        return s
    ck('Upsilon_0 <= sum pi',pi.sum()-Ups(0)+1e-9)
    tot_loss=tot_gain=0; up=[Ups(T) for T in range(Tn+1)]; I=np.triu(np.ones((n,n)),1)
    for T,(O,N,(a,b),th,f,fr) in enumerate(R):
        g=n/(q*f); w=(pi*(T<tx)[:,None]+pi.T*(T<tx)[None])*ex(Q[T])
        ck('w symmetric',-np.abs(w-w.T).max()+1e-9)
        thr=sum(w[x,y] for x,y in th); dQ=Q[T+1]-Q[T]
        grow=(I*O*w/ex(Q[T])*(ex(Q[T+1])-ex(Q[T]))).sum()
        ck('(p1)',-thr+grow-(up[T+1]-up[T])+1e-8)
        L=lambda x,k:(w[x]*O[x]*Nrs[T][k]).sum()
        ck('threats >= Loss(x,k)+Loss(k,x)',thr-L(a,b)-L(b,a)+1e-9); tot_loss+=thr
        ck('Q does not decrease',dQ.min()+1e-12)
        fT=np.zeros(n)
        for x,y in fr: fT[x]+=1; fT[y]+=1
        gb=max(C1,g if reg[T] else 0); dl=(g if reg[T] else 0)
        ck('delta Q <= (3 beta/2n) g-bar g_T (f(x)+f(y))',(1.5*beta/n*gb*dl*(fT[:,None]+fT[None])-dQ).min()+1e-12)
        if dQ.max()<=.5: ck('ex(Q+d)-ex(Q) <= ex(Q)(2(1-eps)d+4d^2)',(ex(Q[T])*(2*(1-ep)*dQ+4*dQ**2)-(ex(Q[T+1])-ex(Q[T]))).min()+1e-9)
        ck('sum f_T(x)^2 <= 2 f_T^2',2*f*f-(fT**2).sum())
        dD=Ds[T+1]-Ds[T]; third=beta/(2*n)*(dD.sum(0)**2).sum(); ck('third product summed <= (beta/2n) 2 (g f)^2',beta/n*(dl*f)**2-third+1e-9)
        Gain=(w*O)@Ds[T]                      # Gain[x,k]=sum_y w O(x,y) D(y,k)
        first2=(I*O*w*beta/(2*n)*(dD@Ds[T]+Ds[T]@dD)).sum(); ck('first two products = (beta/2n) sum dD Gain',-abs(first2-beta/(2*n)*(dD*Gain).sum())+1e-8)
        gn=(beta/n)*sum(g*(Gain[x,k]+Gain[k,x]) for x,k in fr)  # all free claims of the turn, also the ones that are not regular
        ck('growth <= (1-eps)(beta/n) sum g Gain + 2 sum w third + 4 sum w dQ^2',(1-ep)*gn+w.max()*third+4*(I*w*dQ**2).sum()-grow+1e-8 if dQ.max()<=.5 else 0)
    # integral formula for one x: int over zeta of 1[Tup<=T<Tdown] = 1[open]1[T<t_x]ex(Q_T)
    x=int(rng.integers(n)); E=np.array([ex(z[x]) for z in Q]); 
    for y in rng.integers(n,size=5):
        if y==x: continue
        cl=min([T for T in range(Tn) if Os[T][x,y] and not Os[T+1][x,y]]+[Tn+5]); Td=min(tx[x],cl+1)
        zs=np.unique(np.r_[0,E[:,y]])
        for T in range(Tn):
            val=sum((zs[i+1]-zs[i])*(np.flatnonzero(E[:,y]>zs[i])[0]<=T<Td) for i in range(len(zs)-1))
            ck('integral formula',-abs(val-(Os[T][x,y] and T<tx[x])*E[T,y])+1e-9)
    # (F3): e^{2(1-eps)Q} = Psi
    T=int(rng.integers(Tn+1)); ck('e^{2(1-eps)Q} = Psi_T',-np.abs(np.exp(2*(1-ep)*Q[T])-np.exp((1-ep)*beta*(Ds[T]@Ds[T].T)/n)).max()+1e-9)
for k,(v,c) in V.items(): print('%-70s %6d tests  min slack %+.2e %s'%(k,c,v,'ok' if v>=0 else 'VIOLATED'))
z=np.linspace(0,60,600001)
for e in (2e-4,1e-3,.05,.2): print("eps'=%g: max of e^{-(1-eps')z}-e^{-z} divided by eps' = %.4f"%(e,((np.exp(-(1-e)*z)-np.exp(-z))/e).max()))
