import sys,pickle;from cov import *
from multiprocessing import Pool
Cp=28.;E0=.0098
def pts(n):
    # coordinates: scale r=max(w,y) in [E0,..], and the ratio
    P=[]
    a=np.concatenate([np.geomspace(E0,.1,n//2),np.linspace(.1,.9,n)[1:]])
    s=np.linspace(0,1,n)
    for r in a:
        for t in s:P+= [(1-r,t*r),(1-t*r,r)]
    P=np.array(P);x,y=P[:,0],P[:,1];nd=np.maximum(h(x),h(y));m=.02*wgt(P)
    k=(x>=y-1e-9)&(1-x>=.097*y)&(x+y>=1-nd-m)&(nd+(2-x-y)/cg>=1-m);return np.unique(np.round(P[k],6),axis=0)
def job(a):
    S,za,zb,tm=a;lib.setz(za,zb,Cp)
    try:r=solve(S,.1,.1,tmax=tm,tol=3e-4,pool=[],big=400)
    except Exception as e:return None
    if r[2] is None or abs(r[0])>1:return None
    return (za,zb,r[2][:15])
def sl(c,P):
    za,zb,z=c;return slack(np.r_[z,0],.1,.1,P)
def u(P):return np.stack([np.log(np.maximum(1-P[:,0],P[:,1])),1.3*np.arctan2(P[:,1],1.0001-P[:,0])],1)
if __name__=='__main__':
    n=int(sys.argv[1]);T=float(sys.argv[2]);out=sys.argv[3];PT=pts(n);U=u(PT);t0=time.time();rng=np.random.default_rng(int(time.time()));fail=0;log=[]
    try:cert=pickle.load(open(out,'rb'))
    except:cert=[]
    TH=float(os.environ.get("TH",".002"));best=np.full(len(PT),-9.)
    for c in cert:best=np.maximum(best,sl(c,PT))
    print("points",len(PT),"start",len(cert),(best<TH).sum(),flush=True)
    with Pool(4) as pool:
        while (best<TH).any() and time.time()-t0<T:
            bad=np.where(best<TH)[0];i=bad[rng.integers(len(bad))] if (len(cert)+fail)%3 else bad[np.argmin(U[bad,0])];o=bad[np.argsort(((U[bad]-U[i])**2).sum(1))]
            x,y=PT[i];w=max(1-x,.01);J=[]
            w=max(1-PT[o[:12],0].mean(),.004)
            for m in ((12,40) if fail==0 else (max(1,8//fail),max(2,20//fail))):
                for f in (0,1):
                    e=np.exp(rng.normal(0,.35*min(fail,2)+.12,2));J.append((PT[o[:m]],min(.16*w**.6*e[0],.3),min(.085*e[1],.3),5))
            R=[c for c in pool.map(job,J) if c]
            if not R:print("none",PT[i]);continue
            sc=[(sl(c,PT)>=TH) for c in R];g=[(q&(best<TH)).sum() for q in sc];k=int(np.argmax(g));
            G=int(g[k]);log.append("%d:(%.4f,%.4f)+%d"%(len(cert)+(G>0),*PT[i],G));fail=0 if G>=2 else fail+1
            if G>0:cert.append(R[k]);best=np.maximum(best,sl(R[k],PT));pickle.dump(cert,open(out,'wb'))
    print(' '.join(log)[-1500:]);print('lines',len(cert),'left',(best<TH).sum(),'min',best.min(),PT[best.argmin()])
