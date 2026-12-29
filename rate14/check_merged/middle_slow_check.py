# Lemma 18 (the slow system) run literally on a toy game (n about 26, R=2, R_1=6, 42 components). Written by an AI agent.
# Checks at every step: decrease of the potential N, projection onto K'_{r_j}(x) keeps the old row inside, u_j in K'_{r_j};
# at the end of every checkpoint (S1') (heuristic search for phi) and (S2'); total number of steps against the bounds of the lemma;
# (S3): the whole sequence u_j is recomputed from the numbers tau^{t*} and the list of steps ALONE, without the game.
import numpy as np, sys, importlib.util
sd=int(sys.argv[1]); sys.argv=['x',str(sd),'0']
spec=importlib.util.spec_from_file_location('m','middle_rows_check.py'); m=importlib.util.module_from_spec(spec); 
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(m)
rng=np.random.default_rng(sd); m.rng=rng
n=int(rng.integers(22,30)); q=int(np.ceil(np.sqrt(2.05*n))); R=2; R1=3*R; C1=2.0; beta=q*q/n; e1=.01; epsp=8*e1
eps0,eps2,rho0=.30,.12,.15; vs1=.05
while True:
    cT,kind,g,c,plays=m.game(n,q,['rand','star','greedy'][sd%3],1); Tn=len(c)-1
    if Tn>=12: break
b=np.arange(R1+1)/R; reg=(kind==3)&(g<=C1); Dt=np.where(reg,g,0.)
CX=np.array([np.where(cT[x]<m.INF,c[np.minimum(cT[x],Tn),x],9.) for x in range(n)])
ce=np.where(cT<m.INF,np.maximum(1,np.ceil(CX*R-1e-12)),0).astype(int)
tauT=np.array([[0]+[np.flatnonzero(c[:,x]<=b[i]+1e-12).max() for i in range(1,R1+1)] for x in range(n)]) # in turns
nc=R1*R1+R1
def truerow(s): # W[x,alpha,y]
    W=np.zeros((n,nc,n))
    for x in range(n):
        for y in range(n):
            if reg[x,y] and cT[x,y]<s: W[x,(ce[x,y]-1)*R1+ce[y,x]-1,y]=g[x,y]/C1
        for i in range(1,R1+1):
            h=~((cT[x]<s)&(CX[x]<=b[i]+1e-12)); h[x]=False; W[x,R1*R1+i-1]=h
    return W
# ---- everything below uses only tauT (parameter) and s, never the game ----
def mask(s):
    T=np.minimum(tauT,s)/(n*q); A=T[:,:-1][:,:,None,None]<=T[:,1:][None,None]+1/R+1e-12; B=T[:,:-1][None,None]<=T[:,1:][:,:,None,None]+1/R+1e-12
    r=(s>tauT[:,:-1]); r[:,0]=True
    return (A&B&r[:,:,None,None]&r[None,None]).transpose(0,1,3,2) # x,i,j,y
def proj(row,mk):
    D=np.where(mk,row[:R1*R1].reshape(R1,R1,n),0.).reshape(-1,n); D=np.maximum(D,0); 
    for y in np.flatnonzero(D.sum(0)>1):
        v=np.where(mk[:,:,y].ravel(),row[:R1*R1,y],-9e9); w=np.sort(v)[::-1]; cs=np.cumsum(w)-1; k=np.flatnonzero(w-cs/np.arange(1,len(w)+1)>0).max(); D[:,y]=np.maximum(v-cs[k]/(k+1),0)
    H=row[R1*R1:].copy()
    for y in range(n): # nonincreasing isotonic regression, then clip
        bl=[]
        for z in H[:,y]:
            bl.append([z,1])
            while len(bl)>1 and bl[-2][0]<bl[-1][0]:
                a,k=bl.pop(); a2,k2=bl.pop(); bl.append([(a*k+a2*k2)/(k+k2),k+k2])
        H[:,y]=np.clip(np.concatenate([[a]*k for a,k in bl]),0,1)
    return np.vstack([D,H])
hb=lambda z:.5*min(z,1)*(1-min(z,1))
def chis(u,x,v,s):
    T=np.minimum(tauT,s)/(n*q)
    DU=np.concatenate([np.zeros((n,1,n)),np.cumsum(u[:,:R1*R1].reshape(n,R1,R1,n).sum(2),1)],1)*C1; HU=u[:,R1*R1:]
    Dv=v[:R1*R1].reshape(R1,R1,n)*C1; Hv=v[R1*R1:]; Dl=np.cumsum(Dv.sum(1),0)
    F=[np.ones(n)]; F+=list(HU.reshape(-1,n)); F+=list(DU[:,1:].reshape(-1,n)/C1); F+=list(DU[:,1:].transpose(2,1,0).reshape(-1,n)/C1)
    S=(np.einsum('iz,yjz->yij',Dl,HU)+np.einsum('yjz,iz->yij',DU[:,1:],Hv))/n
    lam=Dl.mean(1); rho=np.maximum(np.maximum(1-S,np.array([hb(z) for z in lam])[None,:,None])-vs1,0) # y,i,j
    U=np.einsum('ijk,kjy->iy',Dv,DU[:,:-1])/n
    acc=(rho.transpose(1,2,0)*Dv).sum(1)+Hv*U; e=Hv-1+beta*np.cumsum(acc,0)
    for i in range(R1):
        P=e[i]>0; F.append(P*1.); F+=list((P*rho.transpose(1,2,0)).reshape(-1,n)); F+=list(P*U/C1**2)
        jj=np.array([np.flatnonzero(T[y]<=T[x,i+1]+5/R+1e-12).max() for y in range(n)])
        qv=np.array([(Dl[i]*DU[y,jj[y]]).mean() for y in range(n)]); F.append((Hv[i]>np.exp(-(1-epsp)*beta*qv))*1.)
    F=np.array(F); assert F.min()>=0 and F.max()<=1+1e-9; return F
def step(u,s,st,mk):
    if st[1]==1:
        _,_,al,sg,X,phi=st
        for x in X: u[x,al]+=sg*eps2*phi; u[x]=proj(u[x],mk[x])
    else:
        _,_,x,al,sg,k=st; chi=chis(u,x,u[x],s)[k]; u[x,al]+=sg*eps2*chi; u[x]=proj(u[x],mk[x])
# ---- the construction (uses the game only through the old rows) ----
nu=2.0/(n*q); cps=[int(np.ceil(j*nu*n*q)) for j in range(1000) if int(np.ceil(j*nu*n*q))<=Tn]
u=truerow(0); old=truerow(0); ren=np.zeros(n); steps=[]; US=[u.copy()]; renew=0; kinds=[0,0]; mn=9e9
def viol1(r):
    for al in range(nc):
        for x0 in range(n):
            phi=np.where(r[x0,al]>=0,1.,-1.)
            for it in range(4):
                z=r[:,al]@phi/n; X=np.flatnonzero(np.abs(z)>eps2)
                if len(X)>rho0*n:
                    P=[x for x in X if z[x]>0]; Q=[x for x in X if z[x]<0]; X=P if len(P)>=len(Q) else Q
                    return al,(1 if X is P else -1),[int(x) for x in X],phi
                w=(np.sign(z)[:,None]*r[:,al]).sum(0); phi=np.where(w>=0,1.,-1.)
    return None
for j,s in enumerate(cps):
    if j==0: continue
    mk=mask(s); W=truerow(s)
    for x in range(n):
        if c[s,x]-ren[x]>eps0: old[x]=W[x]; ren[x]=c[s,x]; renew+=1
        assert np.abs(W[x]-old[x]).mean(1).max()<=eps0+1e-9                       # (lip)
        assert np.abs(proj(old[x],mk[x])-old[x]).max()<1e-12                       # old row in K'_{r_j}
        assert np.abs(proj(u[x],mk[x])-u[x]).max()<1e-9                            # u_{j-1} in K'_{r_j} (Lemma 17)
    while True:
        N0=((old-u)**2).mean(2).sum(); v1=viol1(old-u); st=None
        if v1: st=(j,1)+v1
        else:
            for x in range(n):
                M=(old[x]-u[x])@chis(u,x,u[x],s).T/n; k=np.unravel_index(np.argmax(np.abs(M)),M.shape)
                if abs(M[k])>eps2: st=(j,2,x,int(k[0]),(1 if M[k]>0 else -1),int(k[1])); break
        if st is None: break
        step(u,s,st,mk); steps.append(st); kinds[st[1]-1]+=1
        dec=N0-((old-u)**2).mean(2).sum(); need=eps2**2*(len(st[4]) if st[1]==1 else 1); mn=min(mn,dec-need)
        assert dec>=need-1e-9,(st[1],dec,need)
    US.append(u.copy())
# replay from (tauT, steps) alone
u=np.zeros((n,nc,n)); u[:,R1*R1:]=1-np.eye(n)[:,None,:]; ok=np.array_equal(u,US[0]); it=iter(steps); st=next(it,None)
for j,s in enumerate(cps):
    if j==0: continue
    mk=mask(s)
    while st is not None and st[0]==j: step(u,s,st,mk); st=next(it,None)
    ok&=np.array_equal(u,US[j])
print('seed %d n=%d q=%d turns=%d checkpoints=%d renewals=%d (bound %.0f)'%(sd,n,q,Tn,len(cps),renew,n*2.6/eps0))
print('  steps of kind 1: %d (bound %.0f), kind 2: %d (bound %.0f); smallest (decrease of N) - (claimed decrease): %.2e'%(kinds[0],renew*nc/(.5*eps2**2*rho0*n),kinds[1],renew*nc/eps2**2,mn))
print('  replay from tau^{t*} and the steps alone gives the same u_j for all j:',ok)
