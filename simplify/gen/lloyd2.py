import sys;from cov import *;from lloyd import pts,taus
def cap(v):return np.minimum(v,.5)
if __name__=='__main__':
    N=int(sys.argv[1]);e0=float(sys.argv[2]);T=float(sys.argv[3]);seed=int(sys.argv[4]);rng=np.random.default_rng(seed)
    PT=pts(e0,float(os.environ.get("FRAC","7")));sc=lambda Q:np.stack([np.log(1.02*e0+np.maximum(1-Q[:,0],Q[:,1])),1.2*np.arctan2(Q[:,1],1.0001-Q[:,0])],1);U=sc(PT)
    need=np.maximum(h(PT[:,0]),h(PT[:,1]))
    wt=1. # slack measured absolutely
    t0=time.time();pool=[];cert=[]
    if len(sys.argv)>5:
        d=json.load(open(sys.argv[5]));d['cert']=[c for i,c in enumerate(d['cert']) if i not in eval(os.environ.get('DROP','()'))];cert=[(np.array(a),b,c) for a,b,c in d['cert']][:N]
        while len(cert)<N:
            SL=np.array([slack(*c,PT) for c in cert]).max(0);j=SL.argmin();S=np.argsort(((U-U[j])**2).sum(1))[:12];ta,tp=taus(PT[S]);tp=ta if MODE=='sym' else tp;r=solve(PT[S],ta,tp,tmax=1.,tol=3e-3,pool=pool);cert.append((r[2],ta,tp))
    else:
        cen=[rng.integers(len(PT))]
        while len(cen)<N:
            d=np.min([((U-U[c])**2).sum(1) for c in cen],0);cen.append(rng.choice(len(PT),p=d/d.sum()))
        asg=np.argmin([((U-U[c])**2).sum(1) for c in cen],0)
        for i in range(N):
            ta,tp=taus(PT[asg==i]);tp=ta if MODE=='sym' else tp;r=solve(PT[asg==i],ta,tp,tmax=1.,tol=3e-3,pool=pool);cert.append((r[2],ta,tp))
    best=(-9,);last=0
    SL=np.array([np.where(np.abs(s:=slack(*c,PT))<1,s,-9) for c in cert]);
    while time.time()-t0<T:
        m=SL.max(0);asg=SL.argmax(0);mm=m.min()
        if mm>best[0]:best=(mm,[(np.round(c[0],5).tolist(),c[1],c[2]) for c in cert],int((m<0).sum()));last=time.time()
        # pick worst point, let the best-suited clusters absorb it
        j=m.argmin();own=np.array([SL[i][asg==i].min() if (asg==i).any() else .05 for i in range(len(cert))])
        # score: how well could cluster i take j : slack at j plus spare
        sc_=SL[:,j]+rng.uniform(.3,1.5)*np.maximum(own-mm,0)+rng.normal(0,.003,len(cert));i=int(sc_.argmax())
        if (asg==i).sum()==0:sc_[i]+=1
        near=np.argsort(((U-U[j])**2).sum(1))[:rng.integers(1,12)]
        S=set(np.nonzero(asg==i)[0])|set(near[m[near]<mm+.006]);S=sorted(S)
        # optionally drop own points which others cover well
        oth=np.delete(SL,i,0).max(0);S=[p for p in S if oth[p]<mm+rng.choice([.001,.004,1.]) or p==j] or [j]
        ta,tp=cert[i][1],cert[i][2]
        if rng.random()<.35:ta0,tp0=taus(PT[S]);f=np.exp(rng.normal(0,.3,2));ta,tp=float(np.clip(ta0*f[0],.002,.2)),float(np.clip(tp0*f[1],.003,.3))
        ta=round(ta,3);tp=ta if MODE=='sym' else round(tp,3)
        r=solve(PT[S],ta,tp,tmax=1.2,tol=1e-3,pool=pool);
        if len(pool)>9000:pool=pool[-5000:]
        if r[2] is None:continue
        c=(r[2],ta,tp);s=slack(*c,PT);s=np.where(np.abs(s)<1,s,-9);SL2=SL.copy();SL2[i]=s;m2=SL2.max(0)
        cost=lambda m:np.exp(-m/.0012).sum()
        if cost(m2)<cost(m)*np.exp(rng.exponential(.05)):SL=SL2;cert[i]=c
    json.dump(dict(lam=lam,e0=e0,slack=best[0],neg=best[2],cert=best[1]),open(os.environ.get('OUT','l2')+'_%s_%s_%d_%d.json'%(MODE,lam,N,seed),'w'))
    print(MODE,"lam",lam,"N",N,"seed",seed,"best slack %.4f neg %d"%(best[0],best[2]),"last improvement %.0f"%(last-t0))
