import numpy as np,time,sys
from fl import *
def value(M,m,tau,beta,targets,cut=0.,order=None,full=False,**kw):
    """min over Breaker's modes (each target closed or S<=1; or exhaustion of a played pair at a step)"""
    T=M.T;res={}
    from itertools import product
    best=np.inf
    for md in product('CS',repeat=len(targets)):
        z=M.solve(m,tau,beta,('T',[(i,j,t,k) for (i,j,t),k in zip(targets,md)]),**kw);res[md]=z;best=min(best,z)
        if best<=cut and not full: return best,res
    ts=[(t,a,b) for t in range(1,T+1) for a,b in set(M.plays[min(t,T-1)]+(M.plays[t-1]))]
    if order: ts.sort(key=lambda q:order.get(q,9))
    for t,a,b in ts:
        z=M.solve(m,tau,beta,('X',t,a,b),**kw);res[t,a,b]=z;best=min(best,z)
        if best<=cut and not full: return best,res
    return best,res
def v1(p,k=4,s2=6,sub=1,mode=1):
    # p: bm1,bm2,um1,um2,c,a1,a2,Yfrac(of rest)
    b1,b2,u1,u2,c,a1,a2,yf=p; rest=1-b1-b2-u1-u2; Y=rest*yf;R=rest-Y
    wy=np.array([2*(1-(j+.5)/k*c) for j in range(k)]);wy=wy/wy.sum()*Y
    m=[u1,u2,b1,b2,R]+list(wy); K=5+k
    plays=[];tau=[];cls=[]
    for j in range(k):
        for q in range(sub):
            plays.append([(2,5+j),(3,5+j)]);tau.append([b1*c/k/sub,b2*c/k/sub]);cls.append([0,0,1,1,0]+[(10+i if i<=j else 0) for i in range(k)])
    yc=[10+i for i in range(k)]
    for q in range(s2): plays.append([(0,2)]);tau.append([u1*a1/s2]);cls.append([2,0,1,3,0]+yc)
    for q in range(s2): plays.append([(1,3)]);tau.append([u2*a2/s2]);cls.append([2,4,1,3,0]+yc)
    return Model(K,cls,plays),m,tau,[(0,1,len(plays))]
if __name__=='__main__':
    beta=float(sys.argv[1]);seed=int(sys.argv[2]);rng=np.random.default_rng(seed);t0=time.time();best=-1;bp=None;n=0;npos=0
    lo=np.array([.03,.03,.02,.02,.1,.4,.4,.5]);hi=np.array([.3,.3,.2,.2,.7,.75,.75,1])
    while time.time()-t0<50:
        n+=1
        if bp is None or rng.random()<.3 and best<=0: p=lo+(hi-lo)*rng.random(8)
        else: p=np.clip(bp+(hi-lo)*rng.normal(size=8)*.12*rng.choice([1,.3,.1])*(rng.random(8)<.5),lo*.3,hi)
        if p[:4].sum()>.8 or p[5]+p[6]<1.01: continue
        M,m,tau,tg=v1(p)
        L=M.levels(m,tau)
        z,r=value(M,m,tau,beta,tg,cut=max(best,0))
        if z>1e-6: npos+=1
        if z>best+1e-9: best=z;bp=p;log=(round(time.time()-t0,1),n,'z %.5f'%z,np.round(p,3),'xB',np.round(L[-1].sum(1)[2:4],3))
    print('n',n,'npos',npos,'best',best);print(*log)
