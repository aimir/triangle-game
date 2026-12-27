# Breaker's best reply with ALL one-vertex star threats: for every type i and partner class L (union of types, and L=everything)
#   W_iL := sum_{l in L} m_l P_il <= beta/2 (1-S_iL)^2 / P_LL     (S, P averaged over L)      (*)
# RHS is jointly convex in P -> convex-concave procedure: linearise RHS at the previous iterate (always an under-estimate), LP, repeat. minimise z.
import numpy as np, scipy.sparse as sp, highspy
from fx import Sched
def lpsolve(c,M,rl,rh,lo,hi):
    INF=highspy.kHighsInf;h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
    lp=highspy.HighsLp();M=M.tocsc();lp.num_col_=len(c);lp.num_row_=len(rl);lp.col_cost_=c;lp.col_lower_=np.where(np.isinf(lo),-INF,lo);lp.col_upper_=np.where(np.isinf(hi),INF,hi)
    lp.row_lower_=np.where(np.isinf(rl),-INF,rl);lp.row_upper_=np.where(np.isinf(rh),INF,rh);lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data;h.passModel(lp);h.run()
    if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return None
    return np.array(h.getSolution().col_value)
def breaker(s,m,u,beta,mode=None,iters=8,X0=None,allL=True,single=True,verbose=0,tol=1e-5,kmin=.02):
    K,NP,pid=s.K,s.NP,s.pid;m=np.asarray(m,float);T0=s.T if mode is None else mode[3]
    base=('C',0,1,T0) if mode is None else ('X',)+tuple(mode[1:])
    c,c0,M,rl,rh=s.build(m,u,beta,base)
    # drop the built-in star rows (w<=..): they are recognisable as rows whose coefficients are m; rebuild instead with (*)
    A=s.levels(m,u);n0=len(rl);M=M.tocsr()
    keep=np.ones(n0,bool);r=0
    for t in range(T0):
        r+=NP+1;last=(t==T0-1 and base[0]=='X')
        for a,b in s.plays[t]: r+=(1 if t>0 else 0) if last else (2 if t>0 else 1)
        if not last:
            q=len({i for ab in s.plays[t] for i in ab});keep[r:r+q]=False;r+=q
    M=M[keep];rl=rl[keep];rh=rh[keep];Z=s.nv;nv=s.nv+1
    lo=np.zeros(nv);hi=np.full(nv,np.inf);hi[:NP*(s.T+1)]=1;lo[:NP]=1;lo[Z]=-1
    if mode is not None: hi[T0*NP+pid[mode[1],mode[2]]]=0
    cost=np.zeros(nv);cost[Z]=1;cost[s.NP*(s.T+1):s.nv]=1e-7
    x=X0;hist=[]
    Tm=T0 if mode is None else T0-1   # conditions checked at grid times 1..Tm
    for it in range(iters):
        P=np.ones((s.T+1,K,K)) if x is None else s.Pm(x)
        R=[];C=[];V=[];L=[];H=[];n=0
        for t in range(1,Tm+1):
            cl=s.cls[t-1] if t-1<s.T else s.cls[-1];groups={}
            for i,q in enumerate(cl): groups.setdefault(q,[]).append(i)
            Ls=list(groups.values()) if single else []
            if allL and len(groups)>1: Ls.append(list(range(K)))
            Pt=P[t]
            done=set()
            for i in range(K):
                if cl[i]==-1 and -1 in done: continue
                done.add(cl[i])
                Si=A[t]@Pt[i]+Pt@A[t,i]    # S_il for all l : N(l) cap U_i + N(i) cap U_l
                for g in Ls:
                    g=np.array(g);w=m[g]*np.maximum(Pt[i,g],1e-3);pi=w/w.sum()
                    # linear forms: Sbar = sum_l pi_l (A_lk P_ik + A_ik P_lk);  kap = sum pi_l pi_l' P_ll'
                    S0=pi@Si[g];k0=max(kmin,pi@Pt[np.ix_(g,g)]@pi);d=1-S0
                    if d>0: f0=beta/2*d*d/k0;fS=-beta*d/k0;fk=-beta/2*d*d/k0**2
                    else: f0=0;fS=0;fk=0
                    cs=[t*NP+pid[i,g]];vs=[m[g].copy()]
                    # RHS lin: f0+fS*(S-S0)+fk*(k-k0)
                    if fS!=0:
                        cs.append(t*NP+pid[i]);vs.append(-fS*(pi@A[t][g]))
                        cs.append((t*NP+pid[g]).ravel());vs.append((-fS*pi[:,None]*A[t,i][None,:]).ravel())
                        cs.append((t*NP+pid[np.ix_(g,g)]).ravel());vs.append((-fk*np.outer(pi,pi)).ravel())
                    cs.append(np.array([Z]));vs.append(np.array([-1.]))
                    cc=np.concatenate(cs);R.append(np.full(len(cc),n));C.append(cc);V.append(np.concatenate(vs));H.append(f0-fS*S0-fk*k0);n+=1
        Q=sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),(n,nv))
        MM=sp.vstack([sp.hstack([M,sp.csr_matrix((M.shape[0],1))]),Q]);y=lpsolve(cost,MM,np.r_[rl,np.full(n,-np.inf)],np.r_[rh,H],lo,hi)
        if y is None: return np.inf,x,hist
        x=y[:-1];hist.append(y[-1])
        if verbose: print('  it',it,'z %.6f'%y[-1])
        if len(hist)>1 and hist[-2]-hist[-1]<tol: break
    return hist[-1],x,hist
