import numpy as np,time,sys
from fx import *
def two(k=3,ny=2,nu=3,pb=2,share=False,order='ABAB'):
    # types: 0 U1,1 U2,2 B1,3 B2,4 R,5.. Y   ; pb phases for each U-B play series
    ph=[];ns=[];q=0;K=5+k
    if order=='BB':  # both B raised together, single pass over Y
        for j in range(k): ph.append([(2,5+j,q),(3,5+j,q+1)]);ns.append(ny);q+=2
        for i in range(2):
            for _ in range(pb): ph.append([(i,2+(0 if share else i),q)]);ns.append(nu);q+=1
    else:            # B1,U1 first, then B2,U2 (reusing Y)
        for i in range(2):
            for j in range(k): ph.append([(2+i,5+j,q)]);ns.append(ny);q+=1
            for _ in range(pb): ph.append([(i,2+i,q)]);ns.append(nu);q+=1
    return Sched(K,ph,ns,[(0,1)])
if __name__=='__main__':
    beta=float(sys.argv[1]);seed=int(sys.argv[2]);tl=float(sys.argv[3]);kind=sys.argv[4];rng=np.random.default_rng(seed)
    t0=time.time();S=two(order=kind)
    print('T',S.T,'nv',S.nv,'modes',len(S.modes));t1=time.time()
    out=[]
    while time.time()-t0<tl:
        m=np.r_[rng.uniform(.03,.15,2),rng.uniform(.05,.25,2),rng.uniform(.02,.1),rng.uniform(.1,.3,S.K-5)];m/=m.sum()
        # choose amounts from target levels
        u=np.zeros(S.npar);c=rng.uniform(.2,.5);a=.55
        for p in S.ph:
            for x,y,q in p: u[q]=m[x]*(c/(S.K-5) if x in(2,3) else a/2)
        v0,_=S.value(m,u,beta);t2=time.time()
        v,m,u,res=ascend(S,m,u,beta,min(25,tl-(time.time()-t0)))
        x=S.levels(m,u)[-1].sum(1);b=sorted(res,key=res.get)[:4]
        out.append((v,v0,round(time.time()-t2,1),'m',np.round(m,3),'x',np.round(x,2),'act',b))
    out.sort(key=lambda q:-q[0])
    print('runs',len(out));[print('%.4f from %.4f'%o[:2],*o[2:]) for o in out[:4]]
