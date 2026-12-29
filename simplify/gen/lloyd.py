import sys;from cov import *
from concurrent.futures import ProcessPoolExecutor
C11=2.45 if lam==.5 else 1/cg
def inreg(x,y,e0): # needs certificate
    X,Y=1-x,1-y;nd=max(h(x),h(y))
    return y<=x+1e-9 and x+y>=1-nd-1e-9 and nd+ (X+Y)/cg>=1-1e-9 and max(X,y)>=e0-1e-9
def pts(e0,frac=7.):
    S=set()
    def rec(x,y,s):
        X=1-x-s;e=max(max(X,y),e0*.99) # cell [x,x+s]x[y,y+s]
        if s>max(X,y,e0)/frac:
            for i in (0,1):
                for j in (0,1):rec(x+i*s/2,y+j*s/2,s/2)
        else:
            for i in (0,1):
                for j in (0,1):S.add((x+i*s,y+j*s))
    rec(0,0,1.);return np.array(sorted(p for p in S if inreg(p[0],p[1],e0)))
def taus(Q):
    Q=np.asarray(Q);e=np.median(np.minimum(1,np.maximum(1-Q[:,0],Q[:,1])));w=np.median(1-Q[:,0])
    s=1. if MODE=='soft' else .55
    return min(.2*e,.12)*s,min(.35*e,.2)*s
def job(a):
    Q,ta,tp,pool=a;pool=list(pool);n=len(pool);r=solve(Q,ta,tp,tmax=4,tol=1.5e-3,pool=pool);return r[0],r[1],r[2],ta,tp,pool[n:][:150]
if __name__=='__main__':
    N=int(sys.argv[1]);e0=float(sys.argv[2]);T=float(sys.argv[3]);seed=int(sys.argv[4]);rng=np.random.default_rng(seed)
    PT=pts(e0);print("points",len(PT),"lam",lam,flush=True)
    sc=lambda Q:np.stack([np.log(1.02*e0+np.maximum(1-Q[:,0],Q[:,1])),1.2*np.arctan2(Q[:,1],1.0001-Q[:,0])],1)
    U=sc(PT);cen=[rng.integers(len(PT))]
    while len(cen)<N:
        d=np.min([((U-U[c])**2).sum(1) for c in cen],0);cen.append(rng.choice(len(PT),p=d/d.sum()))
    asg=np.argmin([((U-U[c])**2).sum(1) for c in cen],0);t0=time.time();pool=[];best=None
    with ProcessPoolExecutor(4) as ex:
        while time.time()-t0<T:
            js=[(PT[asg==i],)+taus(PT[asg==i])+(pool[-6000:],) for i in range(N) if (asg==i).any()]
            res=list(ex.map(job,js))
            for r in res:pool+=r[5]
            SL=np.array([slack(r[2],r[3],r[4],PT) for r in res]);m=SL.max(0);asg=SL.argmax(0)
            if best is None or m.min()>best[0]:best=(m.min(),[(r[2].tolist(),r[3],r[4]) for r in res],int((m<0).sum()))
            print("t %.0f min slack %.4f neg %d clusters %d | per cluster %s"%(time.time()-t0,m.min(),(m<0).sum(),len(res),' '.join('%.3f'%-r[0] for r in res)),flush=True)
            if len(res)<N: # reseed at the worst point
                j=m.argmin();asg[np.argsort(((U-U[j])**2).sum(1))[:max(5,len(PT)//(4*N))]]=N-1
            # move worst points to nearest-by-lower-bound cluster: random perturbation
            if m.min()<0:
                j=m.argmin();near=np.argsort(((U-U[j])**2).sum(1))[:3];asg[near]=asg[near]
    json.dump(dict(lam=lam,e0=e0,slack=best[0],neg=best[2],cert=best[1]),open('ll_%s_%d_%d.json'%(lam,N,seed),'w'))
    print("best",best[0],best[2])
