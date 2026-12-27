import numpy as np,time,sys
from tree import *
def rnd(rng,Kmax=6,Pmax=7,tree=False):
    K=int(rng.integers(2,Kmax+1));P=int(rng.integers(1,Pmax+1));ph=[];par=[];prev=None
    for q in range(P):
        while True:
            a,b=map(int,rng.integers(0,K,2))
            if (a,b)!=prev and not (a==b and rng.random()<.6): break
        prev=(a,b);ph.append([(a,b,q)]);par.append(q-1 if (not tree or rng.random()<.65 or q==0) else int(rng.integers(0,q)))
    m=np.exp(rng.normal(size=K)*1.2);m/=m.sum();u=np.array([min(m[p[0][0]],m[p[0][1]])*rng.uniform(.05,.6)*(.5 if p[0][0]==p[0][1] else 1) for p in ph]);return K,ph,par,m,u
def show(z,z0,m,u,B,x,beta):
    geo=B.geo(m,u,beta);v=B.true(m,u,beta,x,True);i=np.argsort(-v)[:5]
    print('z %.3f from %.3f'%(z,z0),'T',B.T,'plays',[(p[0][0],p[0][1]) if len(p)==1 else p for p in B.ph],'par',B.parent,'m',np.round(m,3),'u',np.round(u,4),'x_max',np.round(geo[7].max(0),2),'Q %.3f'%geo[4].max(),'bind(state,i,L)',[(int(B.rt[q]),int(B.ri[q]),''.join(str(int(a)) for a in B.rg[q])) for q in i])
if __name__=='__main__':
    beta=float(sys.argv[1]);seed=int(sys.argv[2]);tl=float(sys.argv[3]);per=float(sys.argv[4]);ideal=int(sys.argv[5]);tree=int(sys.argv[6]);qmin=float(sys.argv[7]);smin=float(sys.argv[8]) if len(sys.argv)>8 else 0.
    rng=np.random.default_rng(seed);t0=time.time();out=[];n=0
    while time.time()-t0<tl:
        K,ph,par,m,u=rnd(rng,tree=tree);n+=1;ms=mesh(K,ph,m,u,beta,.5,30)
        if ms is None: continue
        B=Tree(K,ph,ms,par,ideal,smin=smin);
        if sumcap(B,m,u,beta)>.92 or B.geo(m,u,beta)[4].max()<qmin: continue
        z0=B.solve(m,u,beta)[0]
        r=climb(K,ph,m,u,beta,min(per,tl-(time.time()-t0)+1),par,ideal,qmin=qmin,smin=smin)
        if r is not None: out.append((r[0],z0)+r[1:])
    out.sort(key=lambda q:-q[0]);print('beta',beta,'ideal',ideal,'tree',tree,'qmin',qmin,'smin',smin,'tried',n,'runs',len(out),'z',[round(float(o[0]),3) for o in out[:10]])
    for o in out[:4]: show(*o,beta)
