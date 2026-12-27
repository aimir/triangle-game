# Mean-field fluid LP, general version. A step is a list of plays (a,b,tau). See NOTES.md for units.
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
class Model:
    def __init__(s,K,cls,plays):  # plays[t]=list of (a,b); cls[t]=class labels at step t
        s.K,s.cls,s.plays,s.T=K,cls,plays,len(plays)
        s.pl=[(i,j) for i in range(K) for j in range(i,K)]; s.pid={}
        for k,(i,j) in enumerate(s.pl): s.pid[i,j]=s.pid[j,i]=k
        s.NP=len(s.pl); nv=s.NP*(s.T+1); s.fid=[]; s.cp=[]
        for t in range(s.T):
            d={};v=[]
            for i,j in s.pl:
                c=tuple(sorted((cls[t][i],cls[t][j])))
                if c not in d: d[c]=nv;nv+=1
                v.append(d[c])
            s.fid.append(d);s.cp.append(v)
        s.Z=nv;s.nv=nv+1
    def levels(s,m,tau):
        A=[np.zeros((s.K,s.K))]
        for t in range(s.T):
            X=A[-1].copy()
            for (a,b),u in zip(s.plays[t],tau[t]): X[a,b]+=u/m[a];X[b,a]+=u/m[b]
            A.append(X)
        return A
    def build(s,m,tau,beta,mode,starw=None,starfree=()):
        # mode: ('T',[(i,j,t,'C'/'S'),...]) or ('X',t,i,j): Breaker has exhausted pair (i,j) at grid time t
        K,T,NP,pid,Z=s.K,s.T,s.NP,s.pid,s.Z;A=s.levels(m,tau);sz=np.array([m[i]*m[j] if i!=j else m[i]**2/2 for i,j in s.pl])
        T0=T if mode[0]=='T' else mode[1]
        er,ec,ev=[],[],[];ur,uc,uv,ub=[],[],[],[];nu=0
        ks=np.arange(NP)
        for t in range(T0):
            Am=(A[t]+A[t+1])/2;o=t*NP;ro=t*NP
            r=np.zeros(NP)   # forced decay rate of each pair of types in this step: P1 = P0 e^-r - phi e^-r/2
            for (a,b),u in zip(s.plays[t],tau[t]):
                for x,y in ((a,b),(b,a)):
                    for l in range(K): r[pid[x,l]]+=beta*u*Am[y,l]/sz[pid[x,l]]
            er+=[ro+ks]*3;ec+=[o+ks,o+NP+ks,np.array(s.cp[t])];ev+=[-np.exp(-r),np.ones(NP),np.exp(-r/2)]
            ur+=[np.full(2*NP,nu)];uc+=[o+ks,o+NP+ks];uv+=[sz,-sz];ub.append(beta*sum(tau[t]));nu+=1
            for a,b in s.plays[t]:
                for tt in ((t,) if mode[0]=='X' and t==T0-1 else (t,t+1)):  # exhaustion may happen inside the last step
                    r=[(tt*NP+pid[x,l],A[tt][y,l]) for x,y in ((a,b),(b,a)) for l in range(K) if A[tt][y,l]>0]
                    if r: ur.append(np.full(len(r),nu));uc.append(np.array([q[0] for q in r]));uv.append(np.array([q[1] for q in r]));ub.append(1.);nu+=1
        for t in range(1,T0+1 if mode[0]=='T' else T0):
            x=A[t].sum(1);done=set()
            for ab in s.plays[t-1]:
                for i in ab:
                    if i in done or i in starfree: continue
                    done.add(i)
                    w=np.array(m) if starw is None else np.array(m)*starw[i]
                    ur.append(np.full(K+1,nu));uc.append(np.array([t*NP+pid[i,l] for l in range(K)]+[Z]));uv.append(np.r_[w,-1.]);ub.append(beta/2*max(0,1-x[i])**2);nu+=1
        def close(i,j,t):
            nonlocal nu
            ur.append(np.array([nu,nu]));uc.append(np.array([t*NP+pid[i,j],Z]));uv.append(np.array([1.,-1.]));ub.append(0.);nu+=1
        if mode[0]=='X': close(mode[2],mode[3],T0)
        else:
            for i,j,t,md in mode[1]:
                if md=='C': close(i,j,t)
                else:
                    r=[(t*NP+pid[x,l],A[t][y,l]) for x,y in ((i,j),(j,i)) for l in range(K) if A[t][y,l]>0]+[(Z,-1.)]
                    ur.append(np.full(len(r),nu));uc.append(np.array([q[0] for q in r]));uv.append(np.array([q[1] for q in r]));ub.append(1.);nu+=1
        cat=np.concatenate
        Ae=sp.csr_matrix((cat(ev),(cat(er),cat(ec))),(T0*NP,s.nv));Au=sp.csr_matrix((cat(uv),(cat(ur),cat(uc))),(nu,s.nv))
        return Ae,np.zeros(T0*NP),Au,np.array(ub)
    def solve(s,m,tau,beta,mode,ret=False,**k):
        Ae,be,Au,bu=s.build(m,tau,beta,mode,**k)
        lo=np.zeros(s.nv);hi=np.ones(s.nv);hi[s.NP*(s.T+1):]=np.inf;lo[:s.NP]=1
        c=np.zeros(s.nv);c[s.Z]=1
        r=linprog(c,A_ub=Au,b_ub=bu,A_eq=Ae,b_eq=be,bounds=np.c_[lo,hi],method='highs')
        if r.x is None: return (np.inf,None) if ret else np.inf
        if not ret: return r.fun
        PP=np.ones((s.T+1,s.K,s.K))
        for k,(i,j) in enumerate(s.pl): PP[:,i,j]=PP[:,j,i]=r.x[np.arange(s.T+1)*s.NP+k]
        F=[]
        for t in range(s.T):
            d={}
            for k,(i,j) in enumerate(s.pl):
                c=tuple(sorted((s.cls[t][i],s.cls[t][j])));d[c]=d.get(c,0)+r.x[s.cp[t][k]]*(m[i]*m[j] if i!=j else m[i]**2/2)
            F.append({c:v for c,v in d.items() if v>1e-9})
        return r.fun,dict(P=PP,F=F,x=np.array([a.sum(1) for a in s.levels(m,tau)]),eq=r.eqlin.marginals,ub=r.ineqlin.marginals,X=r.x)
    def grad(s,m,tau,beta,mode,info,dirs,eps=1e-6,**k):
        # derivative of LP value along directions (dm,dtau) through the Lagrangian
        g=[]
        for dm,dt in dirs:
            v=[]
            for sg in (1,-1):
                mm=[a+sg*eps*b for a,b in zip(m,dm)];tt=[[a+sg*eps*b for a,b in zip(x,y)] for x,y in zip(tau,dt)]
                Ae,be,Au,bu=s.build(mm,tt,beta,mode,**k)
                v.append(-info['eq']@(Ae@info['X']-be)-info['ub']@(Au@info['X']-bu))
            g.append((v[0]-v[1])/(2*eps))
        return np.array(g)
