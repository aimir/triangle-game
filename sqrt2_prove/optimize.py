"""Heuristic optimiser (NOT part of the proof) for the two-state criterion of twostate.tex.
Unknowns: Lambda (bilinear on a table grid in (a,z)) and p (linear in a). Sequential LP; for the nearly active pairs of
sample states the hedges (h,k) are LP variables. usage: optimize.py seconds out.npz in.npz agrid|- zgrid|- [extra_points.txt]
environment: MRG (margin kept in every inequality), TR (trust region), REG, MAXP (max. number of new active pairs per step)."""
import numpy as np, sys, time, os
import scipy.sparse as sp, highspy as hp
from scipy.interpolate import RegularGridInterpolator
ev=lambda k,x:float(os.environ.get(k,x))
class Model:
    def __init__(s,a,z,extra=None):
        s.a,s.z=np.array(a,float),np.array(z,float);I,J=s.I,s.J=len(a),len(z);s.nL=I*J;s.nv=s.nL+2*I   # Lambda_ij, p_i, q_i=int p
        P=np.array([(x,y) for x in s.a[:-1] for y in s.z]);P=P if extra is None or not len(extra) else np.unique(np.vstack([P,extra]),axis=0)
        s.n=len(P);s.A,s.Z=P.T;s.top=s.Z>=1-1e-12;id=lambda i,j:i*J+j;iq=lambda i:s.nL+I+i
        def loc(g,x):
            c=min(max(np.searchsorted(g,x,side='right')-1,0),len(g)-2);u=(x-g[c])/(g[c+1]-g[c])
            if u<1e-7:return [(c,0.)]+([(c-1,1.)] if c else [])
            if u>1-1e-7:return [(c,1.)]+([(c+1,0.)] if c+1<len(g)-1 else [])
            return [(c,u)]
        R=dict(L=[],q=[],p=[],LA=[],LZ=[]);own=[]
        for t,(x,y) in enumerate(P):
            la,lz=loc(s.a,x),loc(s.z,y);c,u=la[0];r,w=lz[0];d=u*(s.a[c+1]-s.a[c])
            R['L'].append({id(c+i,r+j):(u if i else 1-u)*(w if j else 1-w) for i in(0,1) for j in(0,1)});R['p'].append({s.nL+c:1-u,s.nL+c+1:u});R['q'].append({iq(c):1.,s.nL+c:d*(1-u/2),s.nL+c+1:d*u/2})
            for c,u in la:
                for r,w in lz:
                    ha,hz=s.a[c+1]-s.a[c],s.z[r+1]-s.z[r];R['LA'].append({id(c+1,r):(1-w)/ha,id(c,r):-(1-w)/ha,id(c+1,r+1):w/ha,id(c,r+1):-w/ha});R['LZ'].append({id(c,r+1):(1-u)/hz,id(c,r):-(1-u)/hz,id(c+1,r+1):u/hz,id(c+1,r):-u/hz});own.append(t)
        def mat(rows):
            return sp.csr_matrix(([v for d in rows for v in d.values()],([k for k,d in enumerate(rows) for _ in d],[c for d in rows for c in d])),shape=(len(rows),s.nv))
        s.M={k:mat(v) for k,v in R.items()};s.own=np.array(own);s.m=np.full((s.n,4),-1);s.cnt=np.zeros(s.n,int)
        for k,o in enumerate(own):s.m[o,s.cnt[o]]=k;s.cnt[o]+=1
        for q in range(s.n):s.m[q,s.cnt[q]:]=s.m[q,0]
        s.EQ=mat([{iq(0):1.}]+[{iq(i):1.,iq(i-1):-1.,s.nL+i:-(s.a[i]-s.a[i-1])/2,s.nL+i-1:-(s.a[i]-s.a[i-1])/2} for i in range(1,I)])
    def states(s,v,jac=False):
        M,o=s.M,s.own;L,q,p=M['L']@v,M['q']@v,M['p']@v;la,lz=M['LA']@v,M['LZ']@v;nu=s.Z*np.exp(-q);G=np.maximum((1-s.A)**2/2-L,1e-7);ell=-la-s.Z[o]*p[o]*lz;K=s.Z[o]*lz/G[o];need=np.where(s.top,p*G,0.)
        if not jac:return nu,ell,K,need
        d=sp.diags;return nu,ell,K,need,(d(-nu)@M['q']).tocsr(),(-M['LA']-d(s.Z[o]*p[o])@M['LZ']-d(s.Z[o]*lz)@M['p'][o]).tocsr(),(d(s.Z[o]/G[o])@M['LZ']+d(K/G[o])@M['L'][o]).tocsr(),(d(np.where(s.top,G,0))@M['p']-d(np.where(s.top,p,0))@M['L']).tocsr()
    def pairs(s,S,tau):
        """least (h,k) and the least slack t (>=-tau) that has to be added to make each pair feasible"""
        nu,ell,K,need=S[:4];Q=1-ell;N=len(s.pi);v=np.full(N,-tau);H,W=np.zeros(N),np.zeros(N)
        def go(x,y,t,n):
            a,c=nu[x],nu[y];h,k=need[x]*c,need[y]*a;mx,my=s.m[x],s.m[y];Ax=1-c[:,None]*Q[mx]+t[:,None];Ay=1-a[:,None]*Q[my]+t[:,None];Kx,Ky=np.maximum(K[mx],1e-3),np.maximum(K[my],1e-3)
            for _ in range(n):h=np.minimum(np.maximum(h,((k[:,None]-Ax)/Kx).max(1)),2);k=np.minimum(np.maximum(k,((h[:,None]-Ay)/Ky).max(1)),2)
            return h,k,1-c*s.A[x]-a*s.A[y]+t-h-k
        for q in range(0,N,80000):
            b=np.arange(q,min(N,q+80000));x,y=s.pi[b],s.pj[b];h,k,r=go(x,y,np.full(len(b),-tau),3);H[b],W[b]=h,k;w=r<0;b,x,y=b[w],x[w],y[w]
            if not len(b):continue
            lo=np.full(len(b),-tau);hi=np.where(go(x,y,np.full(len(b),.004),6)[2]<0,1.,.004)
            for i in range(22):
                w=hi-lo>2e-7
                if not w.any():break
                t=(lo+hi)/2;bad=go(x[w],y[w],t[w],6)[2]<0;lo[w]=np.where(bad,t[w],lo[w]);hi[w]=np.where(bad,hi[w],t[w])
            H[b],W[b],_=go(x,y,hi,6);v[b]=hi
        return H,W,v
HT=ev('HT',1.)
def lp(c,A,b,Ae,be,bd):
    h=hp.Highs()
    for k,x in dict(output_flag=False,solver='ipm',run_crossover='off',time_limit=20.,threads=1).items():h.setOptionValue(k,x)
    M=sp.vstack([A,Ae]).tocsc();l=hp.HighsLp();l.num_col_,l.num_row_=len(c),M.shape[0];l.col_cost_=c;l.col_lower_,l.col_upper_=bd[:,0],bd[:,1];l.row_lower_=np.r_[np.full(len(b),-hp.kHighsInf),be];l.row_upper_=np.r_[b,be]
    l.a_matrix_.format_=hp.MatrixFormat.kColwise;l.a_matrix_.start_,l.a_matrix_.index_,l.a_matrix_.value_=M.indptr,M.indices,M.data;h.passModel(l);h.run();x=np.array(h.getSolution().col_value)
    return x if len(x)==len(c) and h.getModelStatus() in(hp.HighsModelStatus.kOptimal,hp.HighsModelStatus.kUnknown) else None
def solve(m,v,tl,tr,reg,mrg,maxp,tau=.004,pen=20.,sl=9.):
    t0=time.time();I,J=m.I,m.J;i0=J-1;m.pi,m.pj=np.triu_indices(m.n)
    def merit(v):r=m.pairs(m.states(v),tau);return v[i0]+reg*v[:m.nL].sum(),max(0,r[2].max()+mrg),r
    f,mv,r=merit(v);best=f+pen*mv;pool=set();print("start beta %.5f viol %.5f pts %d"%(1/(.5-v[i0]),mv,m.n),flush=True)
    while time.time()-t0<tl:
        nu,ell,K,need,Jnu,Jell,JK,Jn=m.states(v,True);h,k,vi=r;o=np.argsort(-vi)[:maxp];o=o[vi[o]>-tau+1e-9];pool|=set(o.tolist());pl=np.array(sorted(pool,key=lambda q:-vi[q])[:2*maxp],int);c=len(pl)
        x,y=m.pi[pl],m.pj[pl];nx,ny=nu[x],nu[y];hh,kk=np.minimum(h[pl],1),np.minimum(k[pl],1);d,H=sp.diags,sp.hstack;Iq=sp.identity(c,format='csr');e=sp.csr_matrix(np.ones((c,1)))
        for wd in (9.,HT*tr+1e-4):
            rows=[H([d(m.A[x])@Jnu[y]+d(m.A[y])@Jnu[x],Iq,Iq,-e])];rhs=[1-mrg-ny*m.A[x]-nx*m.A[y]]
            for x_,y_,n_,h_,k_,first in ((x,y,ny,hh,kk,True),(y,x,nx,kk,hh,False)):
                for t in range(4):
                    w=np.where(m.cnt[x_]>t)[0]
                    if not len(w):continue
                    q=m.m[x_[w],t];b=1-mrg-n_[w]*(1-ell[q]);w2=b+K[q]*h_[w]-k_[w]<sl;w,q,b=w[w2],q[w2],b[w2];Jv=d(1-ell[q])@Jnu[y_[w]]-d(n_[w])@Jell[q]-d(h_[w])@JK[q];Iw=Iq[w];KK=d(-K[q])@Iw;rows.append(H([Jv]+([KK,Iw] if first else [Iw,KK])+[-e[w]]));rhs.append(b)
                w=np.where(m.top[x_])[0];Iw=-Iq[w];O=sp.csr_matrix((len(w),c));rows.append(H([d(n_[w])@Jn[x_[w]]+d(need[x_[w]])@Jnu[y_[w]]]+([Iw,O] if first else [O,Iw])+[sp.csr_matrix((len(w),1))]));rhs.append(-(need[x_]*n_)[w]-mrg/10)
            rows.append(H([-m.M['LZ'],sp.csr_matrix((m.M['LZ'].shape[0],2*c+1))]));rhs.append(m.M['LZ']@v-1e-7)
            Au=sp.vstack(rows).tocsr();bu=np.concatenate(rhs);Ae=H([m.EQ,sp.csr_matrix((I,2*c+1))]).tocsr();cst=np.zeros(m.nv+2*c+1);cst[:m.nL]=reg;cst[i0]+=1;cst[-1]=pen;P=v[m.nL:m.nL+I];Lb=np.repeat((1-m.a[:,None])**2/2,J,1).ravel()
            lo=np.r_[np.maximum(-tr*.02,-v[:m.nL]),np.maximum(-tr*(.3*P+.02),-P),np.full(I,-9.)];hi=np.r_[np.minimum(tr*.02,Lb*.999-v[:m.nL]),tr*(.3*P+.02),np.full(I,9.)];lo[(I-1)*J:I*J]=hi[(I-1)*J:I*J]=0;hi=np.maximum(hi,lo)
            X=lp(cst,Au,bu,Ae,-(m.EQ@v),np.r_[np.c_[lo,hi],np.c_[np.maximum(np.r_[hh,kk]-wd,0),np.r_[hh,kk]+wd],[[0,10.]]])
            if X is None:break
            hh,kk=X[m.nv:m.nv+c],X[m.nv+c:m.nv+2*c]
        if X is None:tr*=.4;continue
        w=v+X[:m.nv];f2,mv2,r2=merit(w);me=f2+pen*mv2;ok=me<best-1e-9;q=r2[2].argmax()
        print("c=%d tr %.4f LPv %.5f beta %.5f viol %.5f %s t=%.1f (%.3f,%.3f)(%.3f,%.3f)"%(c,tr,X[-1],1/(.5-w[i0]),mv2,ok,time.time()-t0,m.A[m.pi[q]],m.Z[m.pi[q]],m.A[m.pj[q]],m.Z[m.pj[q]]),flush=True)
        if ok:v,best,r=w,me,r2;tr=min(tr*1.7,4)
        else:
            tr*=.35;o=np.argsort(-r2[2])[:600];pool|=set(o[r2[2][o]>-mrg-.0005].tolist())
            if tr<2e-5:break
    return v
if __name__=="__main__":
    out,inp=sys.argv[2:4];D=np.load(inp);g=lambda t,x:x if t=='-' else np.array([float(q) for q in t.split(',')]);a,z=g(sys.argv[4],D['a']),g(sys.argv[5],D['z']);ex=np.loadtxt(sys.argv[6]).reshape(-1,2) if len(sys.argv)>6 else None
    m=Model(a,z,ex);L=RegularGridInterpolator((D['a'],D['z']),D['L'])(np.stack(np.meshgrid(a,z,indexing='ij'),-1));L[-1]=(1-a[-1])**2/2+1e-8;p=np.interp(a,D['a'],D['p'])
    v=np.r_[L.ravel(),p,0,np.cumsum((p[1:]+p[:-1])/2*np.diff(a))];v=solve(m,v,float(sys.argv[1]),ev('TR',.1),ev('REG',0),ev('MRG',0),int(ev('MAXP',1500)));np.savez(out,a=a,z=z,L=v[:m.nL].reshape(m.I,m.J),p=v[m.nL:m.nL+m.I])
