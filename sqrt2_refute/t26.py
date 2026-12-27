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
    if z>0: pos=(ph,par,m,u,B); break
    zz.append((z*1.,)*0+(z*Q/((1 if ideal else 1)*(Q+xb**2)),z,ideal,K,len(ph),(ph,par,m,u,B,X)))
ph,par,m,u,B=pos;tree.TOL=1e-3*B.geo(m,u,2.)[4][-1]
print([p[0][:2] for p in ph],par,'ideal',B.ideal,'m',np.round(m,3),'u',u,'x',np.round(B.geo(m,u,2.)[7].max(0),3))
from collections import Counter
sz={(a,b):(m[a]*m[b]*(.5 if a==b else 1)) for ((a,b,q),) in ph};print('budget of each phase / size of its pair:',[(p[0][:2],round(2*u[p[0][2]]/sz[p[0][:2]],2)) for p in ph])
for r in (1,2,3):
    c=Tree(len(m),ph,[4*r]*len(ph),par,B.ideal);c.qdrop=B.qdrop;z=c.solve(m,u,2.)[0]
    L=[]
    for t in range(1,c.T):
        for a,b in {(int(x),int(y)) for x,y,q in zip(c.pa,c.pb,c.pt) if q==t}:
            w=c.cut(t,a,b);w.qdrop=min(w.qdrop,.2*w.geo(m,u,2.)[4].max());L.append((round(float(w.solve(m,u,2.)[0]),2),t,a,b))
    print('refine',r,'none %.2f'%z,'best exhaustions',sorted(L)[:3],flush=True)
