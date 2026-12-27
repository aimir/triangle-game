# Margin formulation. Breaker must be star-safe (hard) and keep S<=1 on played pairs; he wins a schedule if in some mode the margin is <=0:
#  ('C',i,j,t): min P_ij(t); ('X',i,j,t): same for a pair that is about to be played (exhaustion); ('S',i,j,t): min S_ij(t)-1.
# Maker wants min over modes > 0 (inf = Breaker cannot even stay star-safe).
import numpy as np, scipy.sparse as sp, highspy
from scipy.optimize import linprog
class Sched:
    def __init__(s,K,phases,nsub,targets,reveal=None,starpairs=None):
        # phases: list of lists of (a,b,param index); nsub[p] substeps; hidden types form one pool class until first played
        s.K=K;s.ph=phases;s.nsub=nsub;s.targets=targets;s.plays=[];s.wt=[]
        for p,n in zip(phases,nsub):
            for _ in range(n): s.plays.append([(a,b) for a,b,_ in p]);s.wt.append([(q,1/n) for _,_,q in p])
        s.T=len(s.plays);s.npar=1+max(q for w in s.wt for q,_ in w)
        first={}
        for t,pp in enumerate(s.plays):
            for ab in pp:
                for i in ab: first.setdefault(i,t)
        if reveal: first.update(reveal)
        s.first=first
        s.cls=[[i if first.get(i,10**9)<=t else -1 for i in range(K)] for t in range(s.T)]
        s.pl=[(i,j) for i in range(K) for j in range(i,K)];s.NP=len(s.pl)
        s.pid=np.zeros((K,K),int)
        for k,(i,j) in enumerate(s.pl): s.pid[i,j]=s.pid[j,i]=k
        nv=s.NP*(s.T+1);s.cp=[]
        for t in range(s.T):
            d={};v=[]
            for i,j in s.pl:
                c=tuple(sorted((s.cls[t][i],s.cls[t][j])))
                if c not in d: d[c]=nv;nv+=1
                v.append(d[c])
            s.cp.append(np.array(v))
        s.nv=nv
        s.modes=[('S',i,j,s.T) for i,j in targets]+[('C',i,j,s.T) for i,j in targets]
        seen=set()
        for t in range(1,s.T+1):
            for a,b in s.plays[t-1]: s.modes.append(('X',a,b,t))
    def tau(s,u): return [[u[q]*w for q,w in x] for x in s.wt]
    def levels(s,m,u):
        A=np.zeros((s.T+1,s.K,s.K))
        for t,(pp,tt) in enumerate(zip(s.plays,s.tau(u))):
            A[t+1]=A[t]
            for (a,b),x in zip(pp,tt): A[t+1,a,b]+=x/m[a];A[t+1,b,a]+=x/m[b]
        return A
    def build(s,m,u,beta,mode):
        K,NP,pid=s.K,s.NP,s.pid;m=np.asarray(m,float);A=s.levels(m,u);tau=s.tau(u);kind,ti,tj,T0=mode
        I=np.array([q[0] for q in s.pl]);J=np.array([q[1] for q in s.pl]);sz=np.where(I==J,m[I]**2/2,m[I]*m[J]);ks=np.arange(NP)
        R=[];C=[];V=[];lo=[];hi=[];n=0
        def add(r,c,v): R.append(r);C.append(c);V.append(v)
        for t in range(T0):
            Am=(A[t]+A[t+1])/2;o=t*NP;r=np.zeros(NP)
            for (a,b),x in zip(s.plays[t],tau[t]):
                for p,q in ((a,b),(b,a)): np.add.at(r,pid[p],beta*x*Am[q])
            r/=sz
            add(n+ks,o+ks,-np.exp(-r));add(n+ks,o+NP+ks,np.ones(NP));add(n+ks,s.cp[t],np.exp(-r/2));lo.append(np.zeros(NP));hi.append(np.zeros(NP));n+=NP
            add(np.full(NP,n),o+ks,sz);add(np.full(NP,n),o+NP+ks,-sz);lo.append([-np.inf]);hi.append([beta*sum(tau[t])]);n+=1
            last=(t==T0-1 and kind=='X')
            for a,b in s.plays[t]:
                for tt in ((t,) if last else (t,t+1)):
                    if tt>0:
                        for p,q in ((a,b),(b,a)): add(np.full(K,n),tt*NP+pid[p],A[tt,q])
                        lo.append([-np.inf]);hi.append([1.]);n+=1
            if not last:
                x=A[t+1].sum(1)
                for i in sorted({i for ab in s.plays[t] for i in ab}):
                    add(np.full(K,n),(t+1)*NP+pid[i],m);lo.append([-np.inf]);hi.append([beta/2*max(0,1-x[i])**2]);n+=1
        c=np.zeros(s.nv);c0=0
        if kind=='S':
            for p,q in ((ti,tj),(tj,ti)): np.add.at(c,T0*NP+pid[p],A[T0,q])
            c0=-1
        else: c[T0*NP+pid[ti,tj]]=1
        M=sp.csc_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),(n,s.nv))
        return c,c0,M,np.concatenate(lo),np.concatenate(hi)
    def solve(s,m,u,beta,mode,ret=False):
        c,c0,M,rl,rh=s.build(m,u,beta,mode);nP=s.NP*(s.T+1);INF=highspy.kHighsInf
        lo=np.zeros(s.nv);hi=np.full(s.nv,INF);hi[:nP]=1;lo[:s.NP]=1
        if mode[0]!='S': lo[s.pid[mode[1],mode[2]]+s.NP*np.arange(1,s.T+1)]=-1e4
        h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
        lp=highspy.HighsLp();lp.num_col_=s.nv;lp.num_row_=len(rl);lp.col_cost_=c;lp.col_lower_=lo;lp.col_upper_=hi
        lp.row_lower_=np.where(np.isinf(rl),-INF,rl);lp.row_upper_=rh;lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_=M.indptr;lp.a_matrix_.index_=M.indices;lp.a_matrix_.value_=M.data
        h.passModel(lp);h.run()
        if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return (np.inf,None) if ret else np.inf
        v=h.getInfo().objective_function_value+c0
        if not ret: return v
        sol=h.getSolution();return v,(np.array(sol.col_value),np.array(sol.row_dual))
    def grad(s,m,u,beta,mode,info,eps=1e-6):
        X,y=info;g=[]
        def L(m,u):
            c,c0,M,rl,rh=s.build(m,u,beta,mode)
            b=np.where(y>0,np.where(np.isinf(rl),0,rl),rh)   # active side of each row
            return c@X+c0-y@(M@X-b)
        for k in range(s.K+s.npar):
            d=np.zeros(s.K+s.npar);d[k]=eps
            g.append((L(m+d[:s.K],u+d[s.K:])-L(m-d[:s.K],u-d[s.K:]))/(2*eps))
        return np.array(g)
    def value(s,m,u,beta,cap=np.inf,full=True,first=()):
        res={}
        ms=list(first)+[q for q in s.modes if q not in first]
        for q in ms:
            res[q]=s.solve(m,u,beta,q)
            if not full and res[q]<=cap: break
        return min(res.values()),res
    def Pm(s,X): 
        P=np.ones((s.T+1,s.K,s.K))
        for k,(i,j) in enumerate(s.pl): P[:,i,j]=P[:,j,i]=X[np.arange(s.T+1)*s.NP+k]
        return P
def ascend(s,m,u,beta,tl,verbose=0,nact=10,tr=.05,mmin=.01,levmax=None):
    import time
    t0=time.time();m=np.array(m,float);m/=m.sum();u=np.array(u,float);cur,res=s.value(m,u,beta);it=0
    while time.time()-t0<tl and tr>1e-4:
        it+=1
        act=sorted([q for q in res if np.isfinite(res[q])],key=lambda q:res[q])
        act=[q for q in act if res[q]<cur+4*tr+.05][:nact]
        if not act: break
        G=[];V=[]
        for q in act:
            v,info=s.solve(m,u,beta,q,True)
            if info is None: continue
            G.append(s.grad(m,u,beta,q,info));V.append(v)
        G=np.array(G);V=np.array(V);n=s.K+s.npar;x=np.r_[m,u];ok=False
        while tr>1e-4 and time.time()-t0<tl:
            sc=np.r_[np.maximum(m,.03),np.full(s.npar,1.)*np.maximum(u,.01)]*tr*4
            r=linprog(np.r_[np.zeros(n),-1],A_ub=np.c_[-G,np.ones(len(V))],b_ub=V,A_eq=[np.r_[np.ones(s.K),np.zeros(s.npar+1)]],b_eq=[0],
              bounds=[(max(-a,(mmin if k<s.K else 0)-x[k]),a) for k,a in enumerate(sc)]+[(None,None)],method='highs')
            if r.x is None: tr/=2;continue
            m2=m+r.x[:s.K];u2=u+r.x[s.K:n]
            v2,res2=s.value(m2,u2,beta,cap=cur+1e-6,full=False,first=act)
            if v2>cur+1e-6: m,u,cur,res=m2,u2,v2,res2;ok=True;tr=min(tr*1.5,.2);break
            tr/=2.5
        if verbose: print(it,round(time.time()-t0,1),'V %.5f'%cur,'tr %.1e'%tr,'nact',len(V),act[:3],flush=True)
        if not ok or not np.isfinite(cur): break
    return cur,m,u,res
