import numpy as np,time,sys
from br import *
from r1 import two
from r2 import randstruct
beta=float(sys.argv[1]);seed=int(sys.argv[2]);tl=float(sys.argv[3]);kind=sys.argv[4];per=float(sys.argv[5]) if len(sys.argv)>5 else 15
rng=np.random.default_rng(seed);t0=time.time();out=[]
while time.time()-t0<tl:
    if kind in('AB','BB'): S=two(order=kind,k=int(rng.integers(1,4)),ny=2,nu=int(rng.integers(2,4)),pb=1)
    else: K=int(rng.integers(3,7));S=randstruct(rng,K,int(rng.integers(3,8)),2)
    K=S.K;m=np.exp(rng.normal(size=K)*1.);m/=m.sum();u=np.zeros(S.npar)
    for p in S.ph:
        for a,b,q in p: u[q]=max(2e-3,min(m[a],m[b])*rng.uniform(.02,.4)*(.5 if a==b else 1))
    M=modes(S);V0,r=value(M,m,u,beta);t1=time.time()
    if not np.isfinite(V0): continue
    V,m,u,res=ascend(M,m,u,beta,min(per,tl-(time.time()-t0)));out.append((V,V0,S,m,u,M,res,time.time()-t1))
out.sort(key=lambda q:-q[0]);print(kind,'runs',len(out),'best',[round(float(o[0]),4) for o in out[:8]])
for V,V0,S,m,u,M,res,dt in out[:3]:
    A=S.levels(m,u);b=sorted(res,key=lambda q:res[q][0])[:4]
    print('V %.4f from %.4f'%(V,V0),round(dt,1),'plays',[(p[0][0],p[0][1]) if len(p)==1 else p for p in S.ph],'m',np.round(m,3),'u',np.round(u,4),'x',np.round(A[-1].sum(1),2),'modes',[(M[q][0],round(float(res[q][0]),3)) for q in b])
