from replan import *
import time
C=[([(2,0),(2,1),(0,1)],[.39,.113,.497],[.1455,.0193,.0219]),([(1,0),(2,1)],[.209,.668,.123],[.1049,.0075])]
for pl,m,u0 in C:
    m=np.array(m);m/=m.sum();K=3;ph=[[(a,b,q)] for q,(a,b) in enumerate(pl)];a,b=pl[0];s0=m[a]*m[b]/2
    for r in (1.1,1.2,1.3,1.5,1.7,1.9):
        u=np.r_[r*s0,u0[1:]];B=build(K,ph,m,u,2.,1,Tmax=60)
        if B is None or sumcap(B,m,u,2.)>.97: print(pl,'rho',r,'levels too high');continue
        w,z,mo=V(B,m,u,2.);z1=B.cut(B.t1,a,b).solve(m,u,2.)[0] if 0 else None
        # what binds, and the same amounts WITHOUT exhaustion of the first pair
        N=Tree(K,ph,[max(5,int((B.pq==0).sum()))]+[int((B.pq==q).sum()) for q in range(1,len(ph))],None,1);zn=N.solve(m,u,2.)[0]
        nx=min([N.cut(t,int(N.pa[N.pt==t][0]),int(N.pb[N.pt==t][0])).solve(m,u,2.)[0] for t in range(B.t1+1,N.T)]+[9e9])
        X=B.solve(m,u,2.)[1];rows=[]
        if X is not None: v=B.true(m,u,2.,X,True);i=np.argsort(-v)[:3];rows=[(int(B.rt[q]),int(B.ri[q]),B.rg[q].astype(int).tolist(),round(float(v[q]),2)) for q in i]
        print(pl,'rho',r,'exhausted first: V %.2f (none %.2f)'%(w,z),'t1',B.t1,'bind',rows,'| not exhausted: none %.2f, later exhaustion %.2f'%(zn,nx),flush=True)
