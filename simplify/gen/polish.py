import sys;from cov import *;from lloyd import pts
from concurrent.futures import ProcessPoolExecutor
def job(a):
    Q,z,ta,tp,vary,seed=a;rng=np.random.default_rng(seed);t0=time.time();pool=[];best=(slack(np.array(z),ta,tp,Q).min(),z,ta,tp)
    first=True
    while time.time()-t0<float(sys.argv[3]):
        if first and not vary:a_,b_=ta,tp
        else:a_,b_=round(float(np.clip(best[2]*np.exp(rng.normal(0,.2)),.002,.2)),3),round(float(np.clip(best[3]*np.exp(rng.normal(0,.2)),.002,.3)),3)
        first=False
        r=solve(Q,a_,b_,tmax=5,tol=2e-4,pool=pool)
        if r[2] is None:continue
        s=slack(r[2],a_,b_,Q).min()
        if s>best[0]:best=(s,r[2].tolist(),a_,b_)
    return best
if __name__=='__main__':
    d=json.load(open(sys.argv[1]));PT=pts(d['e0'],18.);C=d['cert'];rounds=int(sys.argv[4])
    print(len(PT))
    with ProcessPoolExecutor(4) as ex:
        for rd in range(rounds):
            SL=np.array([slack(np.array(a),b,c,PT) for a,b,c in C]);
            if rd:own=np.array([b[0] for b in B]);SL2=SL+.7*np.maximum(own-own.min(),0)[:,None]
            else:SL2=SL
            asg=SL2.argmax(0);print("round",rd,"cover slack %.4f"%SL.max(0).min(),flush=True)
            B=list(ex.map(job,[(PT[asg==i],C[i][0],C[i][1],C[i][2],1,rd*100+i) if (asg==i).any() else (PT[:1],C[i][0],C[i][1],C[i][2],1,0) for i in range(len(C))]))
            new=[[list(map(float,b[1])),b[2],b[3]] for b in B]
            SL=np.array([slack(np.array(a),b,c,PT) for a,b,c in new]);print(" own",' '.join('%.4f'%b[0] for b in B),"cover %.4f"%SL.max(0).min(),flush=True);C=new
            json.dump(dict(lam=lam,e0=d['e0'],slack=float(SL.max(0).min()),neg=0,cert=C),open(sys.argv[2],'w'))
