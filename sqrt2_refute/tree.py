"""Fluid game on K vertex types: fixed TREE of Maker schedules, non-anticipating Breaker (he shares decisions until branches split and
cannot tell apart types that have not been used on the current path).
State 0 = empty board; step t leads from state src[t] to state t+1 by plays (a,b) of amounts tau (mass units; level of a rises by tau/m_a).
Variables nu_ij(state) in [0,1]: survival of pairs i-j under Breaker's free claims (uniform on each pair of classes).
Open fraction P = G nu, threat fraction h = H nu; G,H depend on the schedule only.
 ideal=0: forced closures are met at random, G=H=exp(-forced).
 ideal=1: Maker always finds partners whose neighbourhoods avoid earlier forced closures until 90% are closed: G=1-forced, H=1 (favours Maker).
Star condition for every state, type i, set L of partner types (single classes, everything, everything but one or two classes):
   W = sum_L m_l P_il <= f + z s f^2/(f+.01) + TOL,  f = beta/2 (1-S)^2/kappa,  S = mean over L of |N(l) cap U_i|+|N(i) cap U_l| (units q), kappa = mean of h_ll' on LxL.
If W>f then Maker wins by raising ONE vertex of type i on L.  s = credit so far = sum m_v x_v^2.  Breaker minimises z; z>0: Maker wins the mean-field game.
Breaker's optimum: sequential LP with trust region (local optimum: z is an upper bound for his true optimum, i.e. errs in Maker's favour)."""
import numpy as np, scipy.sparse as sp, highspy, time
TOL=1e-4;LSETS=1;EXSTAR=0  # EXSTAR=1: the state right after an exhaustion must be star-safe too. LSETS=1: L also runs over 'all but one class', 2: 'all but two classes'
from scipy.optimize import linprog
class Tree:
    def __init__(s,K,phases,nsub,parent=None,ideal=1,kmin=.02,smin=0.):
        # phases[p]=list of (a,b,param); parent[p]=phase whose end state it starts from (-1: empty board; default p-1)
        s.K,s.ph,s.nsub,s.ideal,s.kmin=K,phases,nsub,ideal,kmin;P=len(phases);s.parent=parent if parent is not None else list(range(-1,P-1));s.smin=smin
        s.src=[];pt=[];pa=[];pb=[];pq=[];pw=[];cls=[];end={-1:0};used={-1:()}
        for p in range(P):
            st=end[s.parent[p]];us=set(used[s.parent[p]])|{i for a,b,_ in phases[p] for i in (a,b)};used[p]=tuple(us)
            for _ in range(nsub[p]):
                t=len(s.src);s.src.append(st);st=t+1;cls.append([i if i in us else -1 for i in range(K)])
                for a,b,q in phases[p]: pt.append(t);pa.append(a);pb.append(b);pq.append(q);pw.append(1/nsub[p])
            end[p]=st
        s.end=end;s.npar=max(pq)+1;s.setup(s.src,pt,pa,pb,pq,pw,cls,[])
    def setup(s,src,pt,pa,pb,pq,pw,cls,exh):
        # exh: list of (t,a,b): Breaker closes all pairs a x b inside step t (state t+1 is final there and carries no star conditions)
        K=s.K;s.T=len(src);s.src=np.array(src);s.pt,s.pa,s.pb,s.pq,s.pw=map(np.array,(pt,pa,pb,pq,pw));s.cls=cls;s.exh=exh;ex={t for t,_,_ in exh}
        s.pl=[(i,j) for i in range(K) for j in range(i,K)];s.NP=NP=len(s.pl);s.pid=np.zeros((K,K),int);s.I=np.array([q[0] for q in s.pl]);s.J=np.array([q[1] for q in s.pl])
        for k,(i,j) in enumerate(s.pl): s.pid[i,j]=s.pid[j,i]=k
        s.n0=nv=NP*(s.T+1);cp=[]
        for t in range(s.T):
            d={};v=[]
            for i,j in s.pl:
                c=tuple(sorted((cls[t][i],cls[t][j])))
                if c not in d: d[c]=nv;nv+=1
                v.append(d[c])
            cp.append(v)
        s.cp=np.array(cp);s.Z=nv;s.nv=nv+1
        ri=[];rt=[];rg=[]
        for t in range(s.T):
            if t in ex and not EXSTAR: continue
            gr={}
            for i,q in enumerate(cls[t]): gr.setdefault(q,[]).append(i)
            Ls=list(gr.values())+([list(range(K))] if len(gr)>1 else [])
            if LSETS>=1 and len(gr)>2: Ls+=[[i for i in range(K) if i not in g] for g in gr.values()]
            if LSETS>=2 and len(gr)>3: gv=list(gr.values());Ls+=[[i for i in range(K) if i not in g+h] for x,g in enumerate(gv) for h in gv[:x]]
            for mem in gr.values():
                for g in Ls: v=np.zeros(K);v[g]=1;ri.append(mem[0]);rt.append(t+1);rg.append(v)
        s.ri,s.rt,s.rg=np.array(ri,int),np.array(rt,int),np.array(rg).reshape(-1,K);s.N=len(ri);s.sfree=np.array([t in ex for t in s.pt])
    def cut(s,t0,a,b):
        # tree in which the pair a x b is exhausted during step t0: all later steps of that branch disappear
        dead=set();new={}
        for t in range(s.T):
            if s.src[t]==t0+1 or (s.src[t]-1) in dead: dead.add(t)
        keep=[t for t in range(s.T) if t not in dead]
        for k,t in enumerate(keep): new[t]=k
        c=Tree.__new__(Tree);c.qdrop=s.qdrop;c.K,c.ideal,c.kmin,c.smin,c.npar,c.ph,c.parent=s.K,s.ideal,s.kmin,s.smin,s.npar,s.ph,s.parent
        f=[q for q in range(len(s.pt)) if int(s.pt[q]) in new]
        c.setup([0 if s.src[t]==0 else new[s.src[t]-1]+1 for t in keep],[new[int(s.pt[q])] for q in f],s.pa[f],s.pb[f],s.pq[f],s.pw[f],[s.cls[t] for t in keep],[(new[t],x,y) for t,x,y in s.exh if t in new]+[(new[t0],a,b)]);return c
    def geo(s,m,u,beta):
        T,K,NP=s.T,s.K,s.NP;tau=u[s.pq]*s.pw;dA=np.zeros((T,K,K));np.add.at(dA,(s.pt,s.pa,s.pb),tau/m[s.pa]);np.add.at(dA,(s.pt,s.pb,s.pa),tau/m[s.pb])
        A=np.zeros((T+1,K,K))
        for t in range(T): A[t+1]=A[s.src[t]]+dA[t]
        Am=(A[1:]+A[s.src])/2;sz=np.where(s.I==s.J,m[s.I]**2/2,m[s.I]*m[s.J]);r=np.zeros((T,NP))
        for x,y in ((s.pa,s.pb),(s.pb,s.pa)): np.add.at(r,(s.pt[:,None],s.pid[x]),tau[:,None]*Am[s.pt,y])
        r*=beta/sz;F=np.zeros((T+1,NP))
        for t in range(T):
            f=F[s.src[t]]
            if s.ideal: q=np.minimum(r[t],np.maximum(.9-f,0));f=f+q;q=r[t]-q;F[t+1]=np.where(q>0,1-(1-f)*np.exp(-10*q),f)
            else: F[t+1]=1-(1-f)*np.exp(-r[t])
        G=1-F;H=np.minimum(1,G/.1) if s.ideal else G;x=A.sum(2)
        return A,sz,G,np.bincount(s.pt,tau,T),np.maximum(x**2@m,s.smin),G[:,s.pid],H[:,s.pid],x
    qdrop=0.   # star rows of states with credit below qdrop are ignored
    def Pm(s,X): return X[:s.n0].reshape(s.T+1,s.NP)[:,s.pid]
    def stars(s,m,geo,nu):
        A,GG,HH=geo[0],geo[5],geo[6];t,i,g=s.rt,s.ri,s.rg;Pi=nu[t,i]*GG[t,i];hi=nu[t,i]*HH[t,i];Pt=nu[t]*HH[t]
        w=g*m*Pi+g*m*1e-6;pi=w/w.sum(1,keepdims=True);W=(g*m*Pi).sum(1)
        Sl=np.einsum('nlk,nk->nl',A[t],hi)+np.einsum('nlk,nk->nl',Pt,A[t,i]);Sb=(pi*Sl).sum(1);kl=np.einsum('nlk,nk->nl',Pt,pi);k=(pi*kl).sum(1);return W,pi,Sb,k,Sl,kl
    def fval(s,beta,Sb,k): return beta/2*np.maximum(1-Sb,0)**2/np.maximum(k,s.kmin)
    def true(s,m,u,beta,x,full=False):
        geo=s.geo(m,u,beta);W,pi,Sb,k,_,_=s.stars(m,geo,s.Pm(x));f0=s.fval(beta,Sb,k);sw=geo[4][s.rt];v=np.where(W<1.1*TOL,-1/sw,np.minimum((W-1.1*TOL-f0)*(f0+.01)/np.maximum(f0,1e-6)**2/sw,1e6))
        v=np.where(sw<s.qdrop,-1e9,v);return v if full else v.max()
    def assemble(s,m,u,beta,x,z0=0.):
        T,K,NP,N=s.T,s.K,s.NP,s.N;geo=s.geo(m,u,beta);A,sz,G,tot,cum,GG,HH,_=geo;P=s.Pm(x);ks=np.arange(NP);R=[];C=[];V=[]
        o1=(np.arange(T)[:,None]+1)*NP+ks;o0=s.src[:,None]*NP+ks;r0=np.arange(T)[:,None]*NP+ks
        def add(a,b,c): a,b,c=np.broadcast_arrays(a,b,c);R.append(a.ravel());C.append(b.ravel());V.append(c.ravel())
        add(r0,o0,-1.);add(r0,o1,1.);add(r0,s.cp,1.);n=T*NP;tt=np.arange(T)[:,None];add(n+tt,o0,sz*G[s.src]);add(n+tt,o1,-sz*G[1:])
        rl=[np.zeros(n),np.full(T,-np.inf)];rh=[np.zeros(n),beta*tot];n+=T;npq=len(s.pt)
        for t in (s.src[s.pt],s.pt+1):
            rows=n+np.arange(npq)[:,None];add(rows,t[:,None]*NP+s.pid[s.pa],A[t,s.pb]*HH[t,s.pa]);add(rows,t[:,None]*NP+s.pid[s.pb],A[t,s.pa]*HH[t,s.pb]);rl.append(np.full(npq,-np.inf));rh.append(np.where(s.sfree&(t==s.pt+1),1e3,1.));n+=npq
        W,pi,Sb,k0,Sl,kl=s.stars(m,geo,P);k=np.maximum(k0,s.kmin);t,i=s.rt,s.ri;sw=cum[t];d=np.maximum(1-Sb,0);f0=beta/2*d*d/k;g=f0*f0/(f0+.01);f=f0+z0*sw*g;mu=1+z0*sw*(1-1e-4/(f0+.01)**2);fS=-mu*beta*d/k;fk=np.where(k0>s.kmin,-mu*f0/k,0)
        off=t[:,None]*NP;rows=n+np.arange(N);Wd=np.maximum(W,1e-6)[:,None];Q=np.zeros((N,NP));nn=np.arange(N)[:,None];pid=s.pid;gm=s.rg*m*GG[t,i]
        np.add.at(Q,(nn,pid[i]),gm-fS[:,None]*np.einsum('nl,nlk->nk',pi,A[t])*HH[t,i]-gm/Wd*(fS[:,None]*(Sl-Sb[:,None])+2*fk[:,None]*(kl-k0[:,None])))
        np.add.at(Q,(nn[:,:,None],pid[None]),(-fS[:,None,None]*pi[:,:,None]*A[t,i][:,None,:]-fk[:,None,None]*pi[:,:,None]*pi[:,None,:])*HH[t])
        pt=x[:s.n0].reshape(T+1,NP)[t];sc=1/np.maximum(f0,1e-2);add(rows[:,None],off+ks,Q*sc[:,None]);add(rows,s.Z,-(sw*g+1e-7)*sc)
        rl.append(np.full(N,-np.inf));rh.append(((Q*pt).sum(1)-(W-f)+TOL-z0*sw*g)*sc+np.where(sw<s.qdrop,1e6,0));n+=N
        return sp.csc_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),(n,s.nv)),np.concatenate(rl),np.concatenate(rh)
    def lp(s,M,rl,rh,lo,hi,c):
        h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('time_limit',10.);INF=highspy.kHighsInf
        lp=highspy.HighsLp();lp.num_col_=s.nv;lp.num_row_=len(rl);lp.col_cost_=c;lp.col_lower_=lo;lp.col_upper_=np.where(np.isinf(hi),INF,hi)
        lp.row_lower_=np.where(np.isinf(rl),-INF,rl);lp.row_upper_=rh;lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data;h.passModel(lp);h.run()
        if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return None,None
        sol=h.getSolution();return np.array(sol.col_value),np.array(sol.row_dual)
    def solve(s,m,u,beta,x0=None,iters=40,tol=1e-3,starts=(0,1,2),good=None):
        # best of several starts: 0 linearise at the empty board, 1 spend claims anywhere, 2 linearise at 'claims spread evenly'
        if x0 is not None: return s.run(m,u,beta,x0,iters,tol)
        best=(np.inf,None,None,[])
        for st in starts:
            r=s.run(m,u,beta,None,iters,tol,start=st)
            if r[0]<best[0] and r[2] is not None: best=r
            if good is not None and best[0]<=good: break
        return best
    def run(s,m,u,beta,x0=None,iters=40,tol=1e-3,verbose=0,tr0=.3,start=0):
        T,NP,n=s.T,s.NP,s.n0;c=np.zeros(s.nv);c[s.Z]=1;tr=tr0;hist=[];lo0=np.zeros(s.nv);hi0=np.full(s.nv,np.inf);hi0[:n]=1;lo0[:NP]=1;lo0[s.Z]=-1e4
        for t,a,b in s.exh: hi0[(t+1)*NP+s.pid[a,b]]=0
        if x0 is None:
            x=np.ones(s.nv-1)
            if start==2: g=s.geo(m,u,beta);cum=np.zeros(s.T+1);[cum.__setitem__(t+1,cum[s.src[t]]+g[3][t]) for t in range(s.T)];x[:s.n0]=np.repeat(np.maximum(1-2*beta*cum,.1),s.NP)
            M,rl,rh=s.assemble(m,u,beta,x,0.);q=len(rl)-s.N
            if start==1: cc=np.zeros(s.nv);cc[:n]=.01;y,_=s.lp(M[:q],rl[:q],rh[:q],lo0,hi0,cc)
            else: y,_=s.lp(M,rl,rh,lo0,hi0,c)
            if y is None: return np.inf,None,None,hist     # S<=1 impossible on some played pair
            x=y[:-1];z=s.true(m,u,beta,x);first=False
        else: x=x0;z=np.inf;first=True
        dual=None;hist.append(z)
        for it in range(iters):
            M,rl,rh=s.assemble(m,u,beta,x,min(z,1e3) if np.isfinite(z) else 0.)
            while True:
                lo=lo0.copy();hi=hi0.copy();lo[:n]=np.maximum(lo[:n],np.minimum(x[:n]-tr,1));hi[:n]=np.minimum(hi[:n],np.maximum(x[:n]+tr,0));lo[:n]=np.minimum(lo[:n],hi[:n])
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
    def lagr(s,m,u,beta,x,z,y):
        T,NP=s.T,s.NP;geo=s.geo(m,u,beta);A,sz,G,tot,cum,GG,HH,_=geo;P=s.Pm(x);p=x[:s.n0].reshape(T+1,NP);h=P*HH;gs=[np.zeros(T*NP),((G[s.src]*p[s.src]-G[1:]*p[1:])*sz).sum(1)-beta*tot]
        for t in (s.src[s.pt],s.pt+1): gs.append((A[t,s.pb]*h[t,s.pa]).sum(1)+(A[t,s.pa]*h[t,s.pb]).sum(1)-np.where(s.sfree&(t==s.pt+1),1e3,1.))
        W,_,Sb,k,_,_=s.stars(m,geo,P);f0=s.fval(beta,Sb,k);gs.append((W-TOL-f0-z*cum[s.rt]*f0**2/(f0+.01))*s.sc);return z-y@np.concatenate(gs)
    def grad(s,m,u,beta,x,z,y,eps=1e-6):
        geo=s.geo(m,u,beta);_,_,Sb,k,_,_=s.stars(m,geo,s.Pm(x));s.sc=1/np.maximum(s.fval(beta,Sb,k),1e-2);th=np.r_[m,u];g=np.zeros(len(th))
        for k in range(len(th)):
            e=eps*max(th[k],1e-3);v=[]
            for q in (1,-1): w=th.copy();w[k]+=q*e;v.append(s.lagr(w[:s.K],w[s.K:],beta,x,z,y))
            g[k]=(v[0]-v[1])/(2*e)
        return g
def exhaust(B,m,u,beta,stop=-np.inf,tstep=1,hint=None,verbose=0):
    # Breaker may exhaust one played pair at any step, repeatedly on different branches (greedy over branches). returns best z, tree, log
    best=(np.inf,None);log=[];ts=[(t,a,b) for t in range(1,B.T) for a,b in {(int(x),int(y)) for x,y,q in zip(B.pa,B.pb,B.pt) if q==t} if t%tstep==0 and t not in {e[0] for e in B.exh}]
    if hint is not None: ts.sort(key=lambda q:abs(q[0]-hint))
    for t,a,b in ts:
        c=B.cut(t,a,b);z,x,y,h=c.solve(m,u,beta,starts=(0,1));log.append((t,a,b,z))
        if z<best[0]: best=(z,c)
        if best[0]<=stop: break
    return best[0],best[1],log
def sumcap(B,m,u,beta): # largest x_a+x_b over played pairs
    x=B.geo(m,u,beta)[7];return (x[B.pt+1,B.pa]+x[B.pt+1,B.pb]).max()
def mesh(K,ph,m,u,beta,kap,Tmax,dx=.13):
    n=[]
    for p in ph: n.append(int(max(1,np.ceil(max(max(beta*u[q]/(m[a]*m[b]*(.5 if a==b else 1))/kap,u[q]/min(m[a],m[b])*(2 if a==b else 1)/dx) for a,b,q in p)-1e-9))))
    return n if sum(n)<=Tmax else None
def climb(K,ph,m,u,beta,tl,parent=None,ideal=1,kap=.5,Tmax=30,dx=.13,tr=.15,mmin=.003,qmin=0.,verbose=0,smin=0.,smax=.92):
    """Maker's ascent of z in log-coordinates; plans must keep x_a+x_b<=1 on played pairs, total credit >= qmin; mesh fixed up to factor 1.7, then rebuilt"""
    t0=time.time();best=None
    while time.time()-t0<tl:
        n=mesh(K,ph,m,u,beta,kap,Tmax,dx)
        if n is None: return best
        B=Tree(K,ph,n,parent,ideal,smin=smin);z,x,y,h=B.solve(m,u,beta)
        if y is None: return best
        start=z;t=tr
        while time.time()-t0<tl and t>2e-3:
            g=B.grad(m,u,beta,x,z,y)*np.r_[m,u];g[:K]-=m*g[:K].sum();ok=False
            while t>2e-3 and time.time()-t0<tl:
                st=np.clip(g/(np.abs(g).max()+1e-15)*t*1.5,-t,t);m2=np.maximum(m*np.exp(st[:K]),mmin);m2/=m2.sum();u2=u*np.exp(st[K:])
                n2=mesh(K,ph,m2,u2,beta,kap*1.7,10**6,dx*1.7);sc=sumcap(B,m2,u2,beta)
                if sc>smax or any(a>b for a,b in zip(n2,n)) or B.geo(m2,u2,beta)[4][1:].max()<qmin: t/=2.5;continue
                z2,x2,y2,_=B.solve(m2,u2,beta,x0=x)
                if y2 is not None and np.isfinite(z2) and z2>z+1e-5*(1+abs(z)):
                    z3,x3,y3,_=B.solve(m2,u2,beta)
                    if y3 is not None and z3<z2: z2,x2,y2=z3,x3,y3
                    if z2>z+1e-5*(1+abs(z)): m,u,z,x,y=m2,u2,z2,x2,y2;ok=True;t=min(1.6*t,.4);break
                t/=2.5
            if verbose: print(round(time.time()-t0,1),'z %.5f'%z,'t %.1e'%t)
            if not ok: break
        if best is None or z>best[0]+1e-3*(1+abs(best[0])): best=(z,m,u,B,x)
        else: break
    return best
