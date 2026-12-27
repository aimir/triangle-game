# Maker re-plans after an exhaustion: first pair a x b is closed completely by the end of phase 0 (amount = rho * its size/beta), then new phases follow.
# V(rho) = min over (no further exhaustion, every exhaustion inside the later phases); Breaker chooses WHEN to exhaust, so the plan's value is min over rho in RHO(..).
# V>0: exhausting the first pair would lose for Breaker against this continuation. (rho large alone is an artefact: he is then made to wait too long.)
import numpy as np,time,sys
import tree
from tree import *
tree.EXSTAR=1;tree.LSETS=0;tree.TOL=1e-6
def build(K,ph,m,u,beta,ideal,n1=5,Tmax=26,mul=1):
    n=mesh(K,ph,m,u,beta,.5,60)
    if n is None: return None
    n[0]=max(n1,n[0]);n=[q*mul for q in n]
    if sum(n)>Tmax*mul: return None
    B=Tree(K,ph,n,None,ideal);a,b,_=ph[0][0];t=n[0]-1
    B.setup(B.src,B.pt,B.pa,B.pb,B.pq,B.pw,B.cls,[(t,a,b)]);B.t1=t;return B
def V(B,m,u,beta,cap=-np.inf):
    z=B.solve(m,u,beta,starts=(0,1),good=cap)[0];v=z;mode=None
    if v<=cap: return v,z,mode
    for t in range(B.t1+1,B.T):
        for a,b in sorted({tuple(sorted((int(x),int(y)))) for x,y,q in zip(B.pa,B.pb,B.pt) if q==t}):
            w=B.cut(t,a,b).solve(m,u,beta,starts=(0,1),good=cap)[0]
            if w<v: v=w;mode=(t,a,b)
            if v<=cap: return v,z,mode
    return v,z,mode
def levels(B,m,u,beta): return B.geo(m,u,beta)[7].max(0)
def RHO(ma,mb): return [round(1+q*min(ma,mb),6) for q in (.1,.25,.4)]+[1.07,1.15,1.3,1.5]  # by hand: for small m the safe window is about 1..1+m/2
def plan(K,ph,m,v,beta,ideal,cap=-np.inf,hint=None,qmin=.02,mul=1):
    # v = amounts of the later phases; returns value, best rho, details
    a,b,_=ph[0][0];best=(np.inf,None,None,None,None);rs=RHO(m[a],m[b])
    if hint is not None: rs.sort(key=lambda q:abs(q-abs(hint)))
    for r in rs:
        u=np.r_[r*(m[a]**2/2 if a==b else m[a]*m[b])/beta,v];B=build(K,ph,m,u,beta,ideal,mul=mul,Tmax=34)
        if B is None or sumcap(B,m,u,beta)>.92: return None
        if B.geo(m,u,beta)[4].max()<qmin: return None
        w,z,mo=V(B,m,u,beta,cap=cap)
        if w<best[0]: best=(w,r,mo,B,u)
        if best[0]<=cap: break
        if r==rs[-1] or r>=1.5:   # Breaker may also leave the first pair open (same amounts), with or without exhausting something later
            N=Tree(K,ph,[int((B.pt[B.pq==q].max()-B.pt[B.pq==q].min()+1)) for q in range(len(ph))],None,ideal);N.t1=-1;w,z,mo=V(N,m,u,beta,cap=cap)
            if w<best[0]: best=(w,-r,mo,N,u)   # negative rho marks 'not exhausted'
            if best[0]<=cap: break
    return best
if __name__=='__main__':
    beta=float(sys.argv[1]);seed=int(sys.argv[2]);tl=float(sys.argv[3]);ideal=int(sys.argv[4]);rng=np.random.default_rng(seed);t0=time.time();top=[];n=ev=0
    fl=lambda m:np.maximum(m,.03)/np.maximum(m,.03).sum()
    while time.time()-t0<tl:
        K=int(rng.integers(3,6));P=int(rng.integers(2,5));m=fl(rng.dirichlet(np.ones(K)*1.2));a=int(rng.integers(K));b=a if rng.random()<.6 else int(rng.integers(K))
        ph=[[(a,b,0)]]+[[(int(rng.integers(K)),int(rng.integers(K)),q)] for q in range(1,P)]
        if any(tuple(sorted(p[0][:2]))==tuple(sorted((a,b))) for p in ph[1:]): continue
        v=np.array([np.exp(rng.uniform(np.log(.05),np.log(.7)))*min(m[p[0][0]],m[p[0][1]])*(.5 if p[0][0]==p[0][1] else 1) for p in ph[1:]])
        r=plan(K,ph,m,v,beta,ideal,cap=-5);n+=1
        if r is None: continue
        ev+=1
        if r[0]<=-5 or not np.isfinite(r[0]): continue
        st=.25;t1=time.time()
        while st>.04 and time.time()-t1<tl/5 and time.time()-t0<tl:
            m2=fl(m*np.exp(st*rng.normal(size=K)));v2=v*np.exp(st*rng.normal(size=P-1));r2=plan(K,ph,m2,v2,beta,ideal,cap=r[0],hint=r[1])
            if r2 is None: st*=.96;continue
            ev+=1
            if np.isfinite(r2[0]) and r2[0]>r[0]: m,v,r=m2,v2,r2;st=min(st*1.3,.4)
            else: st*=.94
        top.append((r,m,v,ph,K))
    top.sort(key=lambda q:-q[0][0]);print('beta',beta,'ideal',ideal,'plans',n,'evals',ev,'runs',len(top),'V',[round(float(q[0][0]),2) for q in top[:12]])
    for r,m,v,ph,K in top[:3]:
        B,u=r[3],r[4];f=plan(K,ph,m,v,beta,ideal,mul=2) if time.time()-t0<tl+25 else None
        print('V %.3f'%r[0],'refined',None if f is None else round(float(f[0]),3),'rho',r[1],'mode',r[2],[p[0][:2] for p in ph],'m',np.round(m,3).tolist(),'u',np.round(u,4).tolist(),'x',np.round(levels(B,m,u,beta),2).tolist(),'Q %.3f'%B.geo(m,u,beta)[4].max(),'Q1 %.4f'%B.geo(m,u,beta)[4][B.t1+1])
