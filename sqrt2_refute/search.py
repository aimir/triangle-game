# Maker's search: maximise V = min(z of the full plan, z of every plan cut by an exhaustion). V>0 would be a refutation candidate.
import numpy as np,time,sys
from tree import *
def evalV(B,m,u,beta,cap=-np.inf,order=None):
    """V and dict mode->(z,tree,x,y). Stops as soon as V<=cap."""
    res={};cuts=[(t,a,b) for t in range(1,B.T) for a,b in sorted({tuple(sorted((int(x),int(y)))) for x,y,q in zip(B.pa,B.pb,B.pt) if q==t})]
    ms=[None]+cuts
    if order: ms=[q for q in order if q in ms]+[q for q in ms if q not in order]
    V=np.inf
    for q in ms:
        c=B if q is None else B.cut(*q);z,x,y,h=c.solve(m,u,beta,starts=(0,1),good=cap)
        res[q]=(z,c,x,y);V=min(V,z)
        if V<=cap: break
    return V,res
def climbV(K,ph,m,u,beta,tl,parent=None,ideal=1,kap=.5,Tmax=22,dx=.14,tr=.15,mmin=.003,qmin=.02,smax=.92,verbose=0,nact=5,kind=None,feas=None):
    t0=time.time();best=None
    while time.time()-t0<tl:
        n=mesh(K,ph,m,u,beta,kap,Tmax,dx)
        if n is None: return best
        B=Tree(K,ph,n,parent,ideal);V,res=evalV(B,m,u,beta)
        if not np.isfinite(V): return best
        t=tr
        while time.time()-t0<tl and t>4e-3:
            act=[q for q in sorted(res,key=lambda q:res[q][0]) if np.isfinite(res[q][0]) and res[q][3] is not None and res[q][0]<V+.6*(1+abs(V))][:nact]
            if not act: break
            G=[];v=[]
            for q in act: z,c,x,y=res[q];g=c.grad(m,u,beta,x,z,y)*np.r_[m,u];g[:K]-=m*g[:K].sum();G.append(g);v.append(z)
            G=np.array(G);v=np.array(v);ok=False;N=K+len(u)
            while t>4e-3 and time.time()-t0<tl:
                r=linprog(np.r_[np.zeros(N),-1],A_ub=np.c_[-G,np.ones(len(v))],b_ub=v,bounds=[(-t,t)]*N+[(None,None)],method='highs');st=r.x[:-1]
                m2=np.maximum(m*np.exp(st[:K]),mmin);m2/=m2.sum();u2=u*np.exp(st[K:]);n2=mesh(K,ph,m2,u2,beta,kap*1.6,10**6,dx*1.6)
                if sumcap(B,m2,u2,beta)>smax or any(a>b for a,b in zip(n2,n)) or B.geo(m2,u2,beta)[4][1:].max()<qmin or (feas is not None and not feas(B,m2,u2)): t/=2.5;continue
                V2,res2=evalV(B,m2,u2,beta,cap=V+1e-4*(1+abs(V)),order=act)
                if np.isfinite(V2) and V2>V+1e-4*(1+abs(V)): V,m,u,res=V2,m2,u2,res2;ok=True;t=min(1.6*t,.4);break
                t/=2.5
            if verbose: print(round(time.time()-t0,1),'V %.4f'%V,'t %.1e'%t,act[:3],flush=True)
            if not ok: break
        if best is None or V>best[0]+3e-3*(1+abs(best[0])): best=(V,m,u,B,res)
        else: break
    return best
def showV(V,V0,m,u,B,res,beta):
    q=min(res,key=lambda q:res[q][0]);z,c,x,y=res[q];geo=c.geo(m,u,beta);v=c.true(m,u,beta,x,True);i=np.argsort(-v)[:4]
    print('V %.3f from %.3f'%(V,V0),'T',B.T,[(p[0][0],p[0][1]) if len(p)==1 else p for p in B.ph],'par',B.parent,'m',np.round(m,3).tolist(),'u',np.round(u,4).tolist(),'x',np.round(B.geo(m,u,beta)[7].max(0),2).tolist(),'Q %.3f'%B.geo(m,u,beta)[4].max(),'mode',q,'none %.2f'%res[None][0] if None in res else '','bind',[(int(c.rt[k]),int(c.ri[k]),''.join(str(int(a)) for a in c.rg[k])) for k in i])
if __name__=='__main__':
    from r5 import rnd
    beta=float(sys.argv[1]);seed=int(sys.argv[2]);tl=float(sys.argv[3]);per=float(sys.argv[4]);ideal=int(sys.argv[5]);tree=int(sys.argv[6]);qmin=float(sys.argv[7])
    rng=np.random.default_rng(seed);t0=time.time();out=[];n=0
    while time.time()-t0<tl:
        K,ph,par,m,u=rnd(rng,tree=tree);n+=1;ms=mesh(K,ph,m,u,beta,.5,22,.14)
        if ms is None: continue
        B=Tree(K,ph,ms,par,ideal)
        if sumcap(B,m,u,beta)>.92 or B.geo(m,u,beta)[4].max()<qmin: continue
        V0,_=evalV(B,m,u,beta,cap=-6)
        if V0<=-6: continue
        r=climbV(K,ph,m,u,beta,min(per,tl-(time.time()-t0)+1),par,ideal,qmin=qmin)
        if r is not None: out.append((r[0],V0)+r[1:])
    out.sort(key=lambda q:-q[0]);print('beta',beta,'ideal',ideal,'tree',tree,'qmin',qmin,'tried',n,'runs',len(out),'V',[round(float(o[0]),3) for o in out[:10]])
    for o in out[:3]: showV(*o,beta)
