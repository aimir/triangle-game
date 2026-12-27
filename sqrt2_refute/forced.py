# FORCED families: B1,B2 raised on Y classes, then U1 on B1 and U2 on B2 (orders BB / AB), or shared B; Maker's ascent from random points.
import sys,time,numpy as np
from search import *
def fam(kind,k,pb=1):
    # types 0 U1,1 U2,2 B1,3 B2,4 R,5.. Y
    ph=[];q=0;par=None
    if kind=='BB':
        for j in range(k): ph.append([(2,5+j,q),(3,5+j,q+1)]);q+=2
        for i in (0,1): ph.append([(i,2+i,q)]);q+=1
    elif kind=='AB':
        for i in (0,1):
            for j in range(k): ph.append([(2+i,5+j,q)]);q+=1
            ph.append([(i,2+i,q)]);q+=1
    elif kind=='SH':   # one B, two U's one after the other
        for j in range(k): ph.append([(2,5+j,q)]);q+=1
        for i in (0,1): ph.append([(i,2,q)]);q+=1
    elif kind=='SELF': # U raised on B, then U on itself
        for j in range(k): ph.append([(2,5+j,q)]);q+=1
        ph.append([(0,2,q)]);q+=1;ph.append([(0,0,q)]);q+=1
    elif kind=='TREE': # after B: either U1 on B, or star of U2 on the pool, or B on R
        for j in range(k): ph.append([(2,5+j,q)]);q+=1
        ph+= [[(0,2,q)],[(1,4,q+1)],[(2,4,q+2)],[(0,1,q+3)]];par=list(range(-1,k-1))+[k-1,k-1,k-1,k];q+=4
    return 5+k,ph,par
def start(rng,kind,k):
    K,ph,par=fam(kind,k);um=rng.uniform(.01,.12,2);bm=rng.uniform(.03,.2,2);R=rng.uniform(.01,.3);y=rng.dirichlet(np.ones(k)*3)
    m=np.r_[um,bm,R,y*max(.1,1-um.sum()-bm.sum()-R)];m/=m.sum();c=rng.uniform(.2,.6);a=rng.uniform(.15,.5);u=np.zeros(1+max(q for p in ph for _,_,q in p))
    for p in ph:
        for x,z,q in p: u[q]=m[x]*(c/k if x in(2,3) and z>=5 else a) if x!=z else m[x]*.05
    return K,ph,par,m,u
if __name__=='__main__':
    beta=float(sys.argv[1]);seed=int(sys.argv[2]);tl=float(sys.argv[3]);per=float(sys.argv[4]);ideal=int(sys.argv[5]);kind=sys.argv[6];qmin=float(sys.argv[7]);umin=float(sys.argv[8])
    rng=np.random.default_rng(seed);t0=time.time();out=[];n=0
    # the attack must really happen: U1 reaches level >= umin
    feas=lambda B,m,u:B.geo(m,u,beta)[7][:,0].max()>=umin
    while time.time()-t0<tl:
        n+=1;K,ph,par,m,u=start(rng,kind,int(rng.integers(1,3)));ms=mesh(K,ph,m,u,beta,.6,26,.15)
        if ms is None: continue
        B=Tree(K,ph,ms,par,ideal)
        if sumcap(B,m,u,beta)>.95 or B.geo(m,u,beta)[4].max()<qmin or not feas(B,m,u): continue
        V0,_=evalV(B,m,u,beta,cap=-8)
        if V0<=-8: continue
        r=climbV(K,ph,m,u,beta,min(per,tl-(time.time()-t0)+1),par,ideal,qmin=qmin,kap=.6,Tmax=26,dx=.15,smax=.95,feas=feas)
        if r is not None: out.append((r[0],V0)+r[1:])
    out.sort(key=lambda q:-q[0]);print(kind,'beta',beta,'ideal',ideal,'qmin',qmin,'umin',umin,'tried',n,'runs',len(out),'V',[round(float(o[0]),3) for o in out[:10]])
    for o in out[:2]: showV(*o,beta)
