import numpy as np,time,sys
from br import *
from r1 import two
def randstruct(rng,K,P,ns):
    # random sequence of phases; each phase a random pair of types, substeps ns
    ph=[];prev=None
    for q in range(P):
        while True:
            a,b=rng.integers(0,K,2)
            if (a,b)!=prev and not (a==b and rng.random()<.6): break
        prev=(a,b);ph.append([(int(a),int(b),q)])
    return Sched(K,ph,[ns]*P,[(0,1)])
if __name__=='__main__':
    beta=float(sys.argv[1]);seed=int(sys.argv[2]);tl=float(sys.argv[3]);kind=sys.argv[4];rng=np.random.default_rng(seed);t0=time.time();out=[]
    while time.time()-t0<tl:
        if kind in('AB','BB'): S=two(order=kind,k=int(rng.integers(1,4)),ny=2,nu=int(rng.integers(2,4)),pb=int(rng.integers(1,3)))
        else: K=int(rng.integers(3,7));S=randstruct(rng,K,int(rng.integers(3,9)),2)
        B=Br(S);K=S.K;m=np.exp(rng.normal(size=K)*1.);m/=m.sum();u=np.zeros(S.npar)
        for p in S.ph:
            for a,b,q in p: u[q]=min(m[a],m[b])*rng.uniform(.02,.4)*(.5 if a==b else 1)
        z0,x,y,h=B.solve(m,u,beta)
        if y is None: continue
        z,m,u,x=climb(B,m,u,beta,min(12,tl-(time.time()-t0)));A=S.levels(m,u)
        out.append((z,z0,S,m,u,x))
    out.sort(key=lambda q:-q[0]);print('runs',len(out),'best',[round(o[0],4) for o in out[:8]])
    for z,z0,S,m,u,x in out[:3]:
        A=S.levels(m,u);print('z %.4f from %.4f'%(z,z0),'plays',[(p[0][0],p[0][1]) if len(p)==1 else p for p in S.ph],'m',np.round(m,3),'u',np.round(u,4),'x',np.round(A[-1].sum(1),2))
