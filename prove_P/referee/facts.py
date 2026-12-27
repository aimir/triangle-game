"""Second, separate simulator (numpy, implicit midpoint-free RK4 at half steps) that records C_st etc. and checks every displayed
inequality of Lemma 'facts' and Steps 1-3 of the tie proposition on actual schedules.
Steps 1-3 need an exact tie, which never occurs before x=1, so they are tested in the scaled form with lam = min 2 int ev/(int e)^2 >= 1
(the same derivation with a^2 replaced by lam a^2 in the right places; lam=1 gives (A),(B) back):
 Step1  v<=lam a on e>0;  Step2  1-x_r >= sqrt(lam)((a+P)-Y chi);
 (A_lam) z <= (1-sqrt lam)^2 a^2 + 2 sqrt(lam) int e Y chi - w ;  (B_lam) y >= 2 a kappa + 2 int e g + w + z - (lam-1)a^2 ; (Cc) kappa^2>=w+2 int e g + U."""
import numpy as np, sys, time
rng=np.random.default_rng(int(sys.argv[1])); T0=time.time(); LIM=float(sys.argv[2])
def Kdot(d,m,i,j):
    K=np.zeros_like(d)
    for p,q in ({(i,j),(j,i)}):
        K[p,:]+=m[q]*d[q,:]; K[:,p]+=m[q]*d[:,q]
    return K
def Sm(d,W,m): A=(d*m)@W; return A+A.T
def deriv(d,W,m,i,j,b):
    v=1-Sm(d,W,m)[i,j]; D=-b*W*Kdot(d,m,i,j); D[i,j]-=b*v
    if i!=j: D[j,i]-=b*v
    return D
def rk(d,W,m,i,j,b,h):
    E=np.zeros_like(d); E[i,j]=E[j,i]=1
    k1=deriv(d,W,m,i,j,b);k2=deriv(d+h/2*E,W+h/2*k1,m,i,j,b);k3=deriv(d+h/2*E,W+h/2*k2,m,i,j,b);k4=deriv(d+h*E,W+h*k3,m,i,j,b)
    return d+h*E,W+h/6*(k1+2*k2+2*k3+k4)
def simulate(m,b,plays,h):
    K=len(m); d=np.zeros((K,K)); W=np.ones((K,K)); rec=[[] for _ in m]; Q=[[] for _ in m]; mono=0; Wm=0
    def upd():
        x=d@m; U=W@m
        for a in range(K): Q[a].append((1-x[a])**2-2/b*U[a])
    upd()
    for i,j,l in plays:
        mm=max(m[i],m[j]); n=0
        while l>1e-12 and W[i,j]>1e-6:
            dd=min(h,l)/mm; r=b*(1-Sm(d,W,m)[i,j])+b*W[i,j]*Kdot(d,m,i,j)[i,j]; 
            dd=min(dd,W[i,j]/max(r,1e-9)*.9 if W[i,j]/max(r,1e-9)<2*dd else dd)
            dh,Wh=rk(d,W,m,i,j,b,dd/2); d,W2=rk(dh,Wh,m,i,j,b,dd/2); Wm=max(Wm,(W2-W).max()); W=W2; l-=dd*mm
            v=1-Sm(dh,Wh,m)[i,j]; xh=dh@m; Uh=Wh@m
            for p,q in ({(i,j),(j,i)}):
                sig=(m*dh[q]*(1-Wh[p])).sum(); rec[p].append((m[q]*dd,v,q,xh[q],sig,Uh[q],Wh[q].copy(),W[q].copy()))
            upd()
        if W[i,j]<=1e-6: W[i,j]=W[j,i]=0
    return d,W,rec,Q,Wm
wst={}
def note(k,val): wst[k]=min(wst.get(k,9e9),val)
s=lambda y:y-1+np.exp(-y); cnt=0; tcount=0
H=4e-3
while time.time()-T0<LIM:
    K=int(rng.integers(1,9)); m=np.exp(-rng.random()*4*rng.random(K)); m/=m.sum(); b=float(rng.choice([2,2,2,2.2,4])); foc=int(rng.integers(K))
    L=10**(-2*rng.random()); P=[]
    for _ in range(int(rng.integers(1,40))):
        i=foc if rng.random()<.6 else int(rng.integers(K)); P.append((i,int(rng.integers(K)),5. if rng.random()<.35 else rng.exponential(L)))
    d,W,rec,Q,Wm=simulate(m,b,P,H); cnt+=1; note("W non-increasing (-max increment)",-Wm)
    for i in range(K):
        q=np.array(Q[i]); note("(1) (1-x)^2-2U/b non-decreasing: min increment",np.diff(q).min() if len(q)>1 else 0)
        if not rec[i]: continue
        tcount+=1; R=rec[i]; dt=np.array([r[0] for r in R]); v=np.array([r[1] for r in R]); rt=np.array([r[2] for r in R]); xr=np.array([r[3] for r in R]); sg=np.array([r[4] for r in R]); Ur=np.array([r[5] for r in R])
        Wt=np.array([r[6] for r in R])                    # W_{r_t,.} at play t
        N=len(R); G=1-Wt[:,rt]                            # G[t,s]=1-W_{r_t r_s}(time t)
        low=np.tril(np.ones((N,N),bool)); C=np.where(low,G,G.T); x=dt.sum(); kap=1-x; U=(W@m)[i]
        note("x_i",1-x); note("(1b) kappa^2-U-iint C",kap**2-U-dt@C@dt)
        note("(2a) (1-x_r)^2-U_r",((1-xr)**2-Ur).min()); note("(2b) U_r-int(1-C)2v",(Ur-(1-C)@(2*v*dt)).min())
        lowint=(np.tril(1-C,-1)@dt)+.5*np.diag(1-C)*dt
        note("(3) -|v identity residual|",-abs(1-xr+sg-lowint-v).max()); note("sigma",sg.min())
        # thresholds for (D*)
        o=np.argsort(v,kind="stable"); a=np.cumsum(dt[o]); V=np.cumsum((v*dt)[o]); rat=2*V/a**2; kk=np.argmin(rat); lam=rat[kk]; note("(D*) ratio-1",lam-1)
        es=[rng.random(N),(rng.random(N)<rng.random())*1.,np.ones(N)]; e0=np.zeros(N); e0[o[:kk+1]]=1; es.append(e0)
        for e in es: z=2*(e*sg)@dt; y=2*(e*xr)@dt; note("(4) z-s(y)",z-s(y))
        # tie chain in the scaled form with e=e0
        e=e0; f=1-e; a=(e*dt).sum(); bb=x-a; Y=C@(e*dt); Ph=(1-C)@(f*dt); g=C@(f*dt); w=(e*dt)@Y; eg=(e*g)@dt; sl=np.sqrt(lam)
        note("Step1 lam a-v on e",(lam*a-v[e>0]).min())
        p=np.maximum(Ph,0); chi=np.minimum(1,2*a/(a+p+np.sqrt(p*p+2*a*p)))
        note("Step2",(1-xr-sl*((a+p)-Y*chi)).min()); z=2*(e*sg)@dt; y=2*(e*xr)@dt
        note("(A_lam)",(1-sl)**2*a*a+2*sl*(e*Y*chi)@dt-w-z); note("(B_lam)",y-(2*a*kap+2*eg+w+z-(lam-1)*a*a)); note("(Cc)",kap**2-U-w-2*eg)
print("schedules %d, (schedule,type) pairs %d, step %g ; every entry should be >= -O(step)"%(cnt,tcount,H))
for k,val in wst.items(): print("  %-52s %.3e"%(k,val))
