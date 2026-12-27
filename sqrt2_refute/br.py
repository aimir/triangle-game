# Variables: nu_ij = survival of a pair of types under Breaker's free (class-uniform) claims; open fraction P = G nu, G fixed by the schedule.
# ideal=0 (mean field): forced closures hit N(v) at random: G=H=exp(-forced). ideal=1: Maker always finds partners whose
# neighbourhoods avoid the forced closures as long as at most 90% are closed: threats use H nu with H=1 (Maker-favourable).
# Vectorised: Breaker's best reply (convex-concave procedure) + Maker's gradient ascent over masses and amounts.
# minimise z s.t. for all grid times t>=1, all types i, all classes L (single classes and everything):
#   W := sum_{l in L} m_l P_il <= (1+z*s_t) * beta/2 (1-S_iL)^2/P_LL + 1e-5,   s_t = credit so far = sum m_v x_v^2     (*)
#   so z*s_t = relative slack (negative: Breaker is safe) of the worst one-vertex star threat; 1+z*s_t>1 means Maker wins by a star
# plus fluid dynamics (threats closed at once, free claims class-uniform, budget beta*tau per step) and S<=1 on played pairs.
import numpy as np, scipy.sparse as sp, highspy, time
from fx import Sched
from ccp import lpsolve
class Br:
    def __init__(s,S,kmin=.02,extra=(),exh=None,ideal=0,weight=None,wother=1e-4,t2=0):
        # weight=None: s_t = credit; weight=1: s=1, only rows with t>=t2 are kept
        s.weight=weight;s.wother=wother;s.t2=t2;s.S=S;s.ideal=ideal;s.exh=exh;K=S.K;s.K=K;s.kmin=kmin;T=S.T;NP=S.NP;s.pid=S.pid
        ri=[];rt=[];rg=[]
        for t in range(max(1,t2 if weight is not None else 1),T+1 if exh is None else T):
            cl=S.cls[t-1];gr={}
            for i,q in enumerate(cl): gr.setdefault(q,[]).append(i)
            Ls=[tuple(g) for g in gr.values()]
            for e in extra:
                if tuple(e) not in Ls and all(set(g)<=set(e) or not set(g)&set(e) for g in Ls): Ls.append(tuple(e))
            if len(gr)>1: Ls.append(tuple(range(K)))
            for q,mem in gr.items():
                for g in Ls:
                    v=np.zeros(K);v[list(g)]=1;ri.append(mem[0]);rt.append(t);rg.append(v)
        s.ri=np.array(ri);s.rt=np.array(rt);s.rg=np.array(rg);s.N=len(ri)
        s.pairs=[(t,a,b,q) for t in range(T) for q,(a,b) in enumerate(S.plays[t])]
        s.pt,s.pa,s.pb,_=map(np.array,zip(*s.pairs));s.pq=np.array([S.wt[t][q][0] for t,_,_,q in s.pairs]);s.pw=np.array([S.wt[t][q][1] for t,_,_,q in s.pairs])
        s.I=np.array([q[0] for q in S.pl]);s.J=np.array([q[1] for q in S.pl]);s.cp=np.array(S.cp)-NP*(T+1);s.nf=S.nv-NP*(T+1)
        s.Z=S.nv;s.nv=S.nv+1
    def sw(s,cum):
        return cum[s.rt] if s.weight is None else np.where(s.rt>=s.t2,1.,s.wother)
    def geo(s,m,u,beta):
        S=s.S;T,K,NP=S.T,s.K,S.NP;tau=u[s.pq]*s.pw
        dA=np.zeros((T,K,K));np.add.at(dA,(s.pt,s.pa,s.pb),tau/m[s.pa]);np.add.at(dA,(s.pt,s.pb,s.pa),tau/m[s.pb])
        A=np.concatenate([np.zeros((1,K,K)),np.cumsum(dA,0)]);Am=(A[1:]+A[:-1])/2
        sz=np.where(s.I==s.J,m[s.I]**2/2,m[s.I]*m[s.J])
        r=np.zeros((T,NP))
        for x,y in ((s.pa,s.pb),(s.pb,s.pa)): np.add.at(r,(s.pt[:,None],s.pid[x]),tau[:,None]*Am[s.pt,y])
        r*=beta/sz;tot=np.bincount(s.pt,tau,T);F=np.zeros((T+1,NP))
        for t in range(T):
            if s.ideal:
                f=F[t].copy();q=np.minimum(r[t],np.maximum(.9-f,0));f+=q;q=r[t]-q;f=np.where(q>0,1-(1-f)*np.exp(-10*q),f);F[t+1]=f
            else: F[t+1]=1-(1-F[t])*np.exp(-r[t])
        G=1-F;H=np.minimum(1,G/.1) if s.ideal else G
        return A,sz,G,tot,(A.sum(2)**2@m),H,G[:,s.pid],H[:,s.pid]   # 5th: credit created so far, sum m_v x_v^2 (F4)
    def stars(s,m,geo,nu):
        A,GG,HH=geo[0],geo[6],geo[7];t,i,g=s.rt,s.ri,s.rg;Pi=nu[t,i]*GG[t,i];hi=nu[t,i]*HH[t,i];Pt=nu[t]*HH[t]
        w=g*m*Pi+g*m*1e-6;pi=w/w.sum(1,keepdims=True);W=(g*m*Pi).sum(1);At=A[t]
        Sl=np.einsum('nlk,nk->nl',At,hi)+np.einsum('nlk,nk->nl',Pt,A[t,i]);Sb=(pi*Sl).sum(1)
        kl=np.einsum('nlk,nk->nl',Pt,pi);k=(pi*kl).sum(1);return W,pi,Sb,k,Sl,kl
    def assemble(s,m,u,beta,x,z0=0.):
        S=s.S;T,K,NP,N=S.T,s.K,S.NP,s.N;geo=s.geo(m,u,beta);A,sz,G,tot,cum,H,GG,HH=geo;P=s.S.Pm(x)
        ks=np.arange(NP);R=[];C=[];V=[];o=np.arange(T)[:,None]*NP+ks
        def add(a,b,c): a,b,c=np.broadcast_arrays(a,b,c);R.append(a.ravel());C.append(b.ravel());V.append(c.ravel())
        add(o,o,-1.);add(o,o+NP,1.);add(o,s.cp+NP*(T+1),1.)
        n=T*NP;tt=np.arange(T)[:,None];add(n+tt,o,sz*G[:-1]);add(n+tt,o+NP,-sz*G[1:])
        rl=[np.zeros(n),np.full(T,-np.inf)];rh=[np.zeros(n),beta*tot];n+=T
        npq=len(s.pt)
        for d in (0,1):
            t=s.pt+d;rows=n+np.arange(npq)[:,None]
            add(rows,t[:,None]*NP+s.pid[s.pa],A[t,s.pb]*HH[t,s.pa]);add(rows,t[:,None]*NP+s.pid[s.pb],A[t,s.pa]*HH[t,s.pb]);rl.append(np.full(npq,-np.inf));rh.append(np.where((s.exh is not None)&(t==T),1e3,1.));n+=npq
        W,pi,Sb,k,Sl,kl=s.stars(m,geo,P);k0=k;k=np.maximum(k,s.kmin);t,i=s.rt,s.ri;sw=s.sw(cum);mu=1+z0*sw;d=np.maximum(1-Sb,0);f0=beta/2*d*d/k;f=mu*f0;fS=-mu*beta*d/k;fk=np.where(k0>s.kmin,-f/k,0)
        off=t[:,None]*NP;rows=n+np.arange(N);Wd=np.maximum(W,1e-6)[:,None]
        Q=np.zeros((N,NP));nn=np.arange(N)[:,None];pid=s.pid;gm=s.rg*m*GG[t,i]
        np.add.at(Q,(nn,pid[i]),gm-fS[:,None]*np.einsum('nl,nlk->nk',pi,A[t])*HH[t,i]-gm/Wd*(fS[:,None]*(Sl-Sb[:,None])+2*fk[:,None]*(kl-k0[:,None])))
        np.add.at(Q,(nn[:,:,None],pid[None]),(-fS[:,None,None]*pi[:,:,None]*A[t,i][:,None,:]-fk[:,None,None]*pi[:,:,None]*pi[:,None,:])*HH[t])
        pt=x[:NP*(T+1)].reshape(T+1,NP)[t]
        sc=1/np.maximum(f0,1e-3);add(rows[:,None],off+ks,Q*sc[:,None]);add(rows,s.Z,-(sw*f0+1e-9)*sc);rl.append(np.full(N,-np.inf));rh.append(((Q*pt).sum(1)-(W-f)+1e-5-z0*sw*f0)*sc);n+=N
        M=sp.csc_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),(n,s.nv));return M,np.concatenate(rl),np.concatenate(rh)
    def true(s,m,u,beta,x,full=False):
        geo=s.geo(m,u,beta);W,pi,Sb,k,_,_=s.stars(m,geo,s.S.Pm(x));f0=beta/2*np.maximum(1-Sb,0)**2/np.maximum(k,s.kmin);sw=s.sw(geo[4]);v=((W-1.1e-5)/np.maximum(f0,1e-12)-1)/sw;v=np.where(W<1.1e-5,-1/sw,np.minimum(v,1e6))
        return v if full else v.max()
    def lp(s,M,rl,rh,lo,hi,c):
        h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);INF=highspy.kHighsInf
        lp=highspy.HighsLp();lp.num_col_=s.nv;lp.num_row_=len(rl);lp.col_cost_=c;lp.col_lower_=lo;lp.col_upper_=np.where(np.isinf(hi),INF,hi)
        lp.row_lower_=np.where(np.isinf(rl),-INF,rl);lp.row_upper_=rh;lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data;h.passModel(lp);h.run()
        if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return None,None
        sol=h.getSolution();return np.array(sol.col_value),np.array(sol.row_dual)
    def solve(s,m,u,beta,x0=None,iters=25,tol=1e-4,verbose=0,tr0=.3):
        # sequential LP with trust region on P; every accepted iterate obeys the fluid dynamics exactly, z is its true value
        S=s.S;T,NP=S.T,S.NP;n=NP*(T+1);c=np.zeros(s.nv);c[s.Z]=1;tr=tr0;hist=[]
        lo0=np.zeros(s.nv);hi0=np.full(s.nv,np.inf);hi0[:n]=1;lo0[:NP]=1;lo0[s.Z]=-1e4
        if s.exh is not None: hi0[T*NP+s.pid[s.exh[0],s.exh[1]]]=0
        if x0 is None:
            M,rl,rh=s.assemble(m,u,beta,np.ones(S.nv),0.);q=len(rl)-s.N;cc=np.zeros(s.nv);cc[(T)*NP:n]=.01;cc[n:-1]=0   # feasible start: spend all claims
            y,_=s.lp(M[:q],rl[:q],rh[:q],lo0,hi0,cc)
            if y is None: return np.inf,None,None,hist
            x=y[:-1]
        else: x=x0
        z=s.true(m,u,beta,x) if x0 is None else np.inf;dual=None;hist.append(z);first=x0 is not None
        for it in range(iters):
            M,rl,rh=s.assemble(m,u,beta,x,min(z,1e3) if np.isfinite(z) else 0.)
            while True:
                lo=lo0.copy();hi=hi0.copy()
                if np.isfinite(tr): lo[:n]=np.maximum(lo[:n],np.minimum(x[:n]-tr,1));hi[:n]=np.minimum(hi[:n],np.maximum(x[:n]+tr,0))
                if s.exh is not None: j=T*NP+s.pid[s.exh[0],s.exh[1]];lo[j]=0;hi[j]=0
                y,dl=s.lp(M,rl,rh,lo,hi,c)
                if y is None:
                    if first and tr<1: tr=2.;continue
                    return z,x,dual,hist
                zt=s.true(m,u,beta,y[:-1]);pred=y[-1]
                if zt<z-1e-9 or first: break
                tr/=4
                if tr<1e-4: return z,x,dl,hist
            first=False;gain=z-zt;x=y[:-1];z=zt;dual=dl;hist.append(z)
            if verbose: print(it,'z %.6f pred %.6f tr %.1e'%(z,pred,tr))
            if gain<tol*(1+abs(z)) and abs(pred-z)<10*tol*(1+abs(z)): break
            tr=min(tr*2,1)
        return z,x,dual,hist
    def lagr(s,m,u,beta,x,z,y,pi):
        S=s.S;T,NP=S.T,S.NP;geo=s.geo(m,u,beta);A,sz,G,tot,cum,H,GG,HH=geo;P=S.Pm(x);p=x[:NP*(T+1)].reshape(T+1,NP);h=P*HH
        gs=[np.zeros(T*NP),((G[:-1]*p[:-1]-G[1:]*p[1:])*sz).sum(1)-beta*tot]
        for d in (0,1):
            t=s.pt+d;gs.append((A[t,s.pb]*h[t,s.pa]).sum(1)+(A[t,s.pa]*h[t,s.pb]).sum(1)-np.where((s.exh is not None)&(t==T),1e3,1.))
        W,_,Sb,k,_,_=s.stars(m,geo,P);k=np.maximum(k,s.kmin);f0=beta/2*np.maximum(1-Sb,0)**2/k;gs.append((W-1e-5-f0*(1+z*s.sw(cum)))*s.sc)
        return z-y@np.concatenate(gs)
    def grad(s,m,u,beta,x,z,y,eps=1e-6):
        geo=s.geo(m,u,beta);_,_,Sb,k,_,_=s.stars(m,geo,s.S.Pm(x));s.sc=1/np.maximum(beta/2*np.maximum(1-Sb,0)**2/np.maximum(k,s.kmin),1e-3)
        pi=None;th=np.r_[m,u];g=np.zeros(len(th))
        for k in range(len(th)):
            e=eps*max(th[k],1e-3);v=[]
            for q in (1,-1): w=th.copy();w[k]+=q*e;v.append(s.lagr(w[:s.K],w[s.K:],beta,x,z,y,pi))
            g[k]=(v[0]-v[1])/(2*e)
        return g

def modes(S,tstep=1,**k):
    """None = Maker carries the whole plan out; (t,a,b) = Breaker has closed all pairs a x b during step t and only has to be safe before"""
    M=[(None,Br(S,**k))]
    for t in range(2,S.T+1):
        if t%tstep: continue
        for a,b in {tuple(sorted(p)) for p in S.plays[t-1]}:
            T=Sched.__new__(Sched);T.__dict__.update(S.__dict__);T.T=t;T.plays=S.plays[:t];T.wt=S.wt[:t];T.cls=S.cls[:t]
            nv=S.NP*(t+1);T.cp=[];
            for q in range(t):
                d={};v=[]
                for i,j in S.pl:
                    c=tuple(sorted((S.cls[q][i],S.cls[q][j])))
                    if c not in d: d[c]=nv;nv+=1
                    v.append(d[c])
                T.cp.append(np.array(v))
            T.nv=nv;M.append(((t,a,b),Br(T,exh=(a,b),**k)))
    return M
def value(M,m,u,beta,cap=-np.inf,order=None,warm=None):
    res={};idx=range(len(M)) if order is None else order
    for q in idx:
        key,B=M[q];r=B.solve(m,u,beta)
        res[q]=r
        if r[0]<=cap: break
    return min(r[0] for r in res.values()),res
def ascend(M,m,u,beta,tl,tr=.15,mmin=.004,umin=1e-3,verbose=0,nact=6,box=None):
    from scipy.optimize import linprog
    t0=time.time();K=M[0][1].K;m=np.array(m,float);m/=m.sum();u=np.array(u,float);V,res=value(M,m,u,beta);n=len(u)
    while time.time()-t0<tl and tr>2e-3:
        act=[q for q in sorted(res,key=lambda q:res[q][0]) if np.isfinite(res[q][0]) and res[q][2] is not None][:nact]
        if not act: break
        G=[];v=[]
        for q in act:
            z,x,y,_=res[q];g=M[q][1].grad(m,u,beta,x,z,y)*np.r_[m,u];g[:K]-=m*g[:K].sum();G.append(g);v.append(z)
        G=np.array(G);v=np.array(v);ok=False
        while tr>2e-3 and time.time()-t0<tl:
            r=linprog(np.r_[np.zeros(K+n),-1],A_ub=np.c_[-G,np.ones(len(v))],b_ub=v,bounds=[(-tr,tr)]*(K+n)+[(None,None)],method='highs');st=r.x[:-1]
            m2=np.maximum(m*np.exp(st[:K]),mmin);m2/=m2.sum();u2=np.maximum(u*np.exp(st[K:]),umin)
            if box is not None and not box(m2,u2): tr/=2.5;continue
            V2,res2=value(M,m2,u2,beta,cap=V+1e-5,order=act+[q for q in range(len(M)) if q not in act])
            if V2>V+1e-5 and np.isfinite(V2): V,m,u,res=V2,m2,u2,res2;ok=True;tr=min(1.6*tr,.4);break
            tr/=2.5
        if verbose: print(round(time.time()-t0,1),'V %.5f'%V,'tr %.1e'%tr,'act',[M[q][0] for q in act[:4]],flush=True)
        if not ok: break
    return V,m,u,res
