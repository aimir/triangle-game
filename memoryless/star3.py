"""two2.py plus: from every reachable D a tiny star from a clone of A or of B must be stoppable (necessary condition):
 U_u <= beta*max_{t>=0} q(t), q(t)=t.(1-c)-t.F.t/2, c_k=sum_l X_l F_lk, X_l=m_l d_ul; at the maximiser all hosts must be closed.
 and for one host k alone: m_k F_uk <= beta*max_t (t(1-c_k)-t^2 F_kk/2).
Right sides are convex in F: linearise at the maximiser of the previous round (safe side), iterate.  NUMERICAL."""
import sys,itertools,numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
sys.argv=sys.argv+[]
import importlib.util
sp=importlib.util.spec_from_file_location('two3','two3.py');T=importlib.util.module_from_spec(sp);sp.loader.exec_module(T)
a,beta,N,h,w,nv,nodes,idx,Scoef=T.a,T.beta,T.N,T.h,T.w,T.nv,T.nodes,T.idx,T.Scoef
m=np.array([a,1-a]);P=[[0,1],[1,2]]           # P[k][l] = index of pair
def tmax(c,F,op):                              # argmax over t>=0 of t(1-c)-tFt/2 on the open hosts, t<=6
    best=(0.,np.zeros(2))
    G=[np.zeros(2)]
    for k in range(2):
        if F[k,k]>1e-9: t=np.zeros(2);t[k]=min(6,max(0,(1-c[k])/F[k,k]));G.append(t)
        else: t=np.zeros(2);t[k]=6*(c[k]<1);G.append(t)
    det=F[0,0]*F[1,1]-F[0,1]**2
    if det>1e-9:
        t=np.linalg.solve(F,1-c)
        if (t>=0).all() and (t<=6).all(): G.append(t)
    for t in G:
        v=t@(1-c)-.5*t@F@t
        if v>best[0]: best=(v,t)
    return best
def star_rows(Fv,closed,reach):
    rows=[]
    for D in reach:
        d=np.array(D)*h;dm=np.array([[d[0],d[1]],[d[1],d[2]]])
        F=np.array([[Fv[idx(D,P[k][l])] for l in range(2)] for k in range(2)])
        for u in range(2):
            X=m*dm[u]
            c=X@F
            op=[not closed[idx(D,P[u][k])] for k in range(2)]
            if not any(op): continue
            todo=[(tmax(c,F,op)[1],[k for k in range(2)])]
            for k in range(2):
                if op[k] and F[k,k]>1e-9: t=np.zeros(2);t[k]=max(0,(1-c[k])/F[k,k]);todo.append((np.minimum(t,6),[k]))
            for t,hosts in todo:
                # sum_{k in hosts} m_k F_uk + beta*( sum_kl t_k X_l F_lk + tFt/2 ) <= beta*sum t
                co=np.zeros(3)
                for k in hosts: co[P[u][k]]+=m[k]
                for k in range(2):
                    for l in range(2): co[P[k][l]]+=beta*(t[k]*X[l]+.5*t[k]*t[l])
                rows.append((D,u,co,beta*t.sum(),hosts))
    return rows
def solve(closed,reach,stars,cap=None):
    R=[];C=[];V=[];rhs=[];n=0;tags=[];nt=0
    def slack(kind,D,e):
        tags.append((kind,D,e));R.append(n);C.append(nv+len(tags)-1);V.append(-1.)
    for D in nodes:
        for e in range(3):
            if D[e]==N: continue
            E=list(D);E[e]+=1;E=tuple(E)
            for f in range(3):
                R+=[n,n];C+=[idx(E,f),idx(D,f)];V+=[1.,-1.];rhs.append(0.);n+=1
            if (D not in reach) or closed[idx(D,e)]: continue
            c0=Scoef(np.array(D)*h,e);c=Scoef(np.array(E)*h,e);k=beta*w[e]*h[e];s=1/w[e]
            for f in range(3): R+=[n,n];C+=[idx(D,f),idx(E,f)];V+=[(w[f]+.5*k*c0[f])*s,(-w[f]+.5*k*c[f])*s]
            slack('play',D,e);rhs.append(k*s);n+=1
    for D,u,co,r,hosts in stars:
        for f in range(3):
            if co[f]: R.append(n);C.append(idx(D,f));V.append(co[f])
        slack('star',D,(u,tuple(hosts)));rhs.append(r);n+=1
    q=len(tags);A=coo_matrix((V,(R,C)),shape=(n,nv+q)).tocsr()
    ub=np.ones(nv+q);ub[:nv][closed]=0;ub[nv:]=1e3;lb=np.zeros(nv+q)
    for e in range(3): lb[idx((0,0,0),e)]=1.
    r=linprog(np.concatenate([np.full(nv,1e-7),np.ones(q)]),A_ub=A,b_ub=rhs,bounds=np.c_[lb,ub],method='highs-ipm')
    return r,tags
if __name__=='__main__':
    import time;t0=time.time()
    closed=np.zeros(nv,bool)
    for D in nodes:
        for e in range(3):
            if D[e]==N: closed[idx(D,e)]=True
    reach=T.reachable(closed);F=None;stars=[];last=None;tl=float(sys.argv[5]) if len(sys.argv)>5 else 90
    it=0
    while time.time()-t0<tl:
        r,tags=solve(closed,reach,stars)
        if r.x is None: print('solver',r.message[:60]);break
        F=r.x[:nv];sl=r.x[nv:]
        vp=sum(s for t,s in zip(tags,sl) if t[0]=='play');vs=sum(s for t,s in zip(tags,sl) if t[0]=='star')
        bad=[(t,s) for t,s in zip(tags,sl) if s>1e-5]
        # true star violation at F
        new=star_rows(F,closed,reach);tv=[(sum(co*[F[idx(D,f)] for f in range(3)])-r0,D,u,hs) for D,u,co,r0,hs in new]
        tr=max(tv)[0] if tv else 0
        print('it %d t %.0f: play viol %.5f, star viol in LP %.5f, true worst star %.5f, open conditions %d, reach %d'%(it,time.time()-t0,vp,vs,tr,len(tags),len(reach)),flush=True)
        ch=False
        pb=[(t,s) for t,s in bad if t[0]=='play']
        if pb:
            mx=max(s for _,s in pb)
            for (k,D,e),s in pb:
                if s>.5*mx:
                    for G in itertools.product(range(D[0],N+1),range(D[1],N+1),range(D[2],N+1)): closed[idx(G,e)]=True
            ch=True
            if any(closed[idx((0,0,0),e)] for e in range(3)): print('closed at the start: NO SOLUTION FOUND');break
            reach=T.reachable(closed);new=[z for z in new if z[0] in reach]
        if not ch and vs<1e-5 and tr<1e-4: print('SOLUTION');break
        stars=new;it+=1
    np.savez('star3_%g_%g_%d.npz'%(a,beta,N),F=F,closed=closed,h=h,N=N,a=a)
