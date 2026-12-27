# second-order (small level) regime: check  sum_i m_i (f_i-W_i)|_{L=all} = (3 or 5) Q + 3 xbar^2   and   z <= -(1+xbar^2/Q)   on random many-type plans
import numpy as np,time,sys
import tree
from tree import *
from r5 import rnd
rng=np.random.default_rng(int(sys.argv[1]));tree.LSETS=0;t0=time.time();rat=[];zz=[];n=0
while time.time()-t0<25:
    ideal=int(rng.integers(0,2));K,ph,par,m,u=rnd(rng,Kmax=6,Pmax=6);m=np.maximum(m,float(sys.argv[3]));m/=m.sum();sc=float(sys.argv[2])
    B=Tree(K,ph,[4]*len(ph),None,ideal);x=B.geo(m,u,2.)[7][-1].max();u=u*sc/x;g=B.geo(m,u,2.);Q=g[4][-1];B.qdrop=.2*Q;tree.TOL=1e-3*Q
    # skip plans that need more a x b pairs than exist (exhaustion)
    z,X,y,h=B.solve(m,u,2.)
    if not np.isfinite(z): continue
    W,pi,Sb,k,_,_=B.stars(m,g,B.Pm(X));f=B.fval(2.,Sb,k);al=(B.rg.sum(1)==K)&(B.rt==B.T);cl=np.array(B.cls[-1]);tot=0
    for i,w,ff in zip(B.ri[al],W[al],f[al]): tot+=(ff-w)*(m[i] if cl[i]>=0 else m[cl==-1].sum())
    xb=g[7][-1]@m;claims=(B.Pm(X)[-1]*g[5][-1]);used=(1-m@claims@m)/ (4*u.sum());n+=1
    if used>.999: rat.append((tot/((3 if ideal else 5)*Q+3*xb**2)))
    zz.append((z*1.,)*0+(z*Q/((1 if ideal else 1)*(Q+xb**2)),z,ideal,K,len(ph),(ph,par,m,u,B,X)))
bad=max((q for q in zz if q[1]<0),key=lambda q:q[1]);zz=np.array([q[:5] for q in zz]);print('plans',n,'identity ratio: n',len(rat),'median %.3f range %.3f..%.3f'%(np.median(rat),min(rat),max(rat)))
for i in (0,1): q=zz[zz[:,2]==i];ok=q[q[:,1]<0];print('ideal',i,'plans',len(q),'z<0:',len(ok),'largest z among them %.3f'%ok[:,1].max(),'largest z Q/(Q+xbar^2) %.3f'%ok[:,0].max(),'positive ones (exhaustible or not):',np.round(q[q[:,1]>=0][:,1],2)[:12])

ph,par,m,u,B,X=bad[5];g=B.geo(m,u,2.);v=B.true(m,u,2.,X,True);i=np.argsort(-v)[:4];print('worst z %.3f ideal'%bad[1],B.ideal,[p[0][:2] for p in ph],par,'m',np.round(m,3),'u',u,'x',np.round(g[7][-1],4),'rows',[(int(B.rt[q]),int(B.ri[q]),B.rg[q].astype(int).tolist()) for q in i],'nu',np.round(B.Pm(X)[B.rt[i[0]]],3).tolist())
