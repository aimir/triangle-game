import numpy as np,time,sys
from br import *
from r1 import two
IDEAL=int(sys.argv[6]) if len(sys.argv)>6 else 1
# search over Maker schedules with adaptive meshing: one step closes at most a fraction kap of any played pair of types
def mesh(K,ph,m,u,beta,kap,Tmax):
    n=[]
    for p in ph:
        r=max(beta*u[q]/(m[a]*m[b]*(.5 if a==b else 1)) for a,b,q in p); r=max(r,max(u[q]/m[a]/.12 for a,b,q in p)*kap,max(u[q]/m[b]/.12 for a,b,q in p)*kap)
        n.append(int(max(1,np.ceil(r/kap-1e-9))))
    return n if sum(n)<=Tmax else None
def run(K,ph,m,u,beta,tl,kap=.35,Tmax=28,box=.6,**k):
    t0=time.time();V=None
    while time.time()-t0<tl:
        n=mesh(K,ph,m,u,beta,kap,Tmax)
        if n is None: return V
        S=Sched(K,ph,n,[(0,1)]);M=modes(S)
        def bx(m2,u2):
            for p,nn in zip(ph,n):
                for a,b,q in p:
                    if beta*u2[q]/nn>box*m2[a]*m2[b]*(.5 if a==b else 1): return False
            return m2.min()>.002
        old=None if V is None else V[0]
        v,m,u,res=ascend(M,m,u,beta,tl-(time.time()-t0),box=bx,umin=1e-4,**k);V=(v,m,u,S,M,res)
        if old is not None and v<old+1e-3*abs(old): break
    return V
def rnd(rng,kind):
    if kind=='rand': K=int(rng.integers(2,7));P=int(rng.integers(2,8));ph=[];prev=None
    else:
        S=two(order=kind,k=int(rng.integers(1,3)),ny=1,nu=1,pb=1);ph=S.ph;K=S.K;P=0
    for q in range(P):
        while True:
            a,b=map(int,rng.integers(0,K,2))
            if (a,b)!=prev and not (a==b and rng.random()<.6): break
        prev=(a,b);ph.append([(a,b,q)])
    m=np.exp(rng.normal(size=K)*1.);m/=m.sum();u=np.zeros(1+max(q for p in ph for _,_,q in p))
    for p in ph:
        for a,b,q in p: u[q]=min(m[a],m[b])*rng.uniform(.05,.6)*(.5 if a==b else 1)
    return K,ph,m,u
def show(o):
    V,V0,m,u,S,M,res=o;A=S.levels(m,u);b=sorted(res,key=lambda q:res[q][0])[:4]
    print('V %.4f from %.4f'%(V,V0),'T',S.T,'plays',[(p[0][0],p[0][1]) if len(p)==1 else p for p in S.ph],'m',np.round(m,3),'u',np.round(u,4),'x',np.round(A[-1].sum(1),2),'modes',[(M[q][0],round(float(res[q][0]),3)) for q in b])
if __name__=='__main__':
    beta=float(sys.argv[1]);seed=int(sys.argv[2]);tl=float(sys.argv[3]);kind=sys.argv[4];per=float(sys.argv[5])
    rng=np.random.default_rng(seed);t0=time.time();out=[]
    while time.time()-t0<tl:
        K,ph,m,u=rnd(rng,kind);n=mesh(K,ph,m,u,beta,.35,28)
        if n is None: continue
        M=modes(Sched(K,ph,n,[(0,1)]),ideal=IDEAL);V0,r=value(M,m,u,beta)
        if not np.isfinite(V0): continue
        V=run(K,ph,m,u,beta,min(per,tl-(time.time()-t0)))
        if V is None: continue
        out.append((V[0],V0)+V[1:])
    out.sort(key=lambda q:-q[0]);print(kind,'runs',len(out),'best',[round(float(o[0]),4) for o in out[:8]])
    for o in out[:3]: show(o)
