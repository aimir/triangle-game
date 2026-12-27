# Mean-field fluid LP: best reply of a schedule-knowing Breaker to a fixed Maker schedule.
# types 0..K-1 with masses m; steps (a,b,tau): plays of amount tau (level increase tau/m_a at a, tau/m_b at b; 2tau/m_a if a==b)
# cls[t][i] = class of type i at step t (Breaker must treat types of one class alike in step t)
# closed pairs in mass^2 units; one step gives beta*tau claims. Star safety: w_i <= beta/2 (1-x_i)^2 + z.
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
def levels(m,steps):
    K=len(m); A=[np.zeros((K,K))]
    for a,b,tau in steps:
        X=A[-1].copy(); X[a,b]+=tau/m[a]; X[b,a]+=tau/m[b]; A.append(X)   # a==b gives 2tau/m_a
    return A
def solve(m,steps,cls,beta,targets=(),closed_mode=None,starfree=(),exhaust=None,zfix=None,obj='z',ret=False,starw=None):
    """targets: list of (i,j,t,mode) mode 'C' closed at grid time t, 'S' S_ij<=1 at grid time t."""
    m=np.array(m,float);K=len(m);T=len(steps);A=levels(m,steps)
    pid={};pl=[]
    for i in range(K):
        for j in range(i,K): pid[i,j]=pid[j,i]=len(pl);pl.append((i,j))
    NP=len(pl);s=np.array([m[i]*m[j] if i!=j else m[i]**2/2 for i,j in pl])
    nv=NP*(T+1); fid=[]
    for t in range(T):
        d={}
        for k,(i,j) in enumerate(pl):
            c=tuple(sorted((cls[t][i],cls[t][j])))
            if c not in d: d[c]=nv;nv+=1
        fid.append(d)
    Z=nv;nv+=1
    P=lambda t,i,j:t*NP+pid[i,j]
    er,ec,ev,eb=[],[],[],[];ur,uc,uv,ub=[],[],[],[];ne=0;nu=0
    lo=np.zeros(nv);hi=np.ones(nv);hi[NP*(T+1):]=np.inf
    lo[:NP]=1
    for t,(a,b,tau) in enumerate(steps):
        Am=(A[t]+A[t+1])/2
        co=[{} for _ in range(NP)]
        def forced(i,l,c):
            k=pid[i,l]
            for tt in (t,t+1): co[k][tt*NP+k]=co[k].get(tt*NP+k,0)+c/2
        bud={}
        for l in range(K):
            for (u,v) in ((a,b),(b,a)):
                c=beta*tau*Am[v,l]
                if c>0:
                    forced(u,l,c)
                    for tt in (t,t+1): kk=P(tt,u,l);bud[kk]=bud.get(kk,0)+c/2
        for k,(i,j) in enumerate(pl):
            c=tuple(sorted((cls[t][i],cls[t][j])));r=co[k]
            r[t*NP+k]=r.get(t*NP+k,0)-s[k]; r[(t+1)*NP+k]=r.get((t+1)*NP+k,0)+s[k]; r[fid[t][c]]=s[k]
            for kk,v in r.items(): er.append(ne);ec.append(kk);ev.append(v)
            eb.append(0);ne+=1
            kk=fid[t][c]; bud[kk]=bud.get(kk,0)+s[k]
        for kk,v in bud.items(): ur.append(nu);uc.append(kk);uv.append(v)
        ub.append(beta*tau);nu+=1
        for tt in (t,t+1):
            row={}
            for l in range(K):
                for (u,v) in ((a,b),(b,a)):
                    if A[tt][v,l]>0: kk=P(tt,u,l);row[kk]=row.get(kk,0)+A[tt][v,l]
            if row:
                for kk,v in row.items(): ur.append(nu);uc.append(kk);uv.append(v)
                ub.append(1);nu+=1
    lastt=T if exhaust is None else exhaust[0]
    for t in range(lastt+1):
        x=A[t].sum(1)
        for i in range(K):
            if i in starfree: continue
            if t>0 and not (i in steps[t-1][:2]) : continue   # only recently raised vertices can newly violate
            for l in range(K):
                w=m[l] if starw is None else m[l]*starw[t][i][l]
                if w>0: ur.append(nu);uc.append(P(t,i,l));uv.append(w)
            ur.append(nu);uc.append(Z);uv.append(-1);ub.append(beta/2*max(0,1-x[i])**2);nu+=1
    if exhaust is None:
        for (i,j,t,mode) in targets:
            if mode=='C': ur+= [nu,nu];uc+=[P(t,i,j),Z];uv+=[1,-1];ub.append(0);nu+=1
            else:
                row={}
                for l in range(K):
                    for (u,v) in ((i,j),(j,i)):
                        if A[t][v,l]>0: kk=P(t,u,l);row[kk]=row.get(kk,0)+A[t][v,l]
                for kk,v in row.items(): ur.append(nu);uc.append(kk);uv.append(v)
                ur.append(nu);uc.append(Z);uv.append(-1);ub.append(1);nu+=1
    else:
        t,i,j=exhaust; ur+=[nu,nu];uc+=[P(t,i,j),Z];uv+=[1,-1];ub.append(0);nu+=1
    Ae=sp.csr_matrix((ev,(er,ec)),(ne,nv));Au=sp.csr_matrix((uv,(ur,uc)),(nu,nv))
    c=np.zeros(nv);c[Z]=1
    if zfix is not None: hi[Z]=zfix
    r=linprog(c,A_ub=Au,b_ub=ub,A_eq=Ae,b_eq=eb,bounds=np.c_[lo,hi],method='highs')
    if r.x is None: return (np.inf,None) if ret else np.inf
    if ret:
        PP=np.ones((T+1,K,K))
        for t in range(T+1):
            for k,(i,j) in enumerate(pl): PP[t,i,j]=PP[t,j,i]=r.x[t*NP+k]
        F=[{c:r.x[k]*sum(s[q] for q,(i,j) in enumerate(pl) if tuple(sorted((cls[t][i],cls[t][j])))==c) for c,k in fid[t].items()} for t in range(T)]
        return r.x[Z],dict(P=PP,F=F,A=A,x=np.array([a.sum(1) for a in A]))
    return r.x[Z]
