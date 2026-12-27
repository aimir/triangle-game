# Numerical test, on random schedules, of every general inequality used in D_proof.tex. Usage: check_blocks.py seed runs

import numpy as np,sys
rng=np.random.default_rng(int(sys.argv[1]));N=int(sys.argv[2])
Sf=lambda y:y+np.expm1(-y)
w1=w2=w3=w4=w5=w6=w7=w9=9;w8=0
def dW(m,d,W,i,j):
    K=len(m);dK=np.zeros((K,K))
    v=np.zeros((K,K));v[i,j]=v[j,i]=1
    dK=(v*m)@d+(d*m)@v
    S=(m*d[i])@W[:,j]+(m*d[j])@W[:,i]
    g=-2*dK*W;g[i,j]-=2*(1-S)
    if i!=j:g[j,i]=g[i,j]
    return g,S
for run in range(N):
    K=rng.integers(3,7);m=np.exp(-rng.random(K)*rng.choice([1,4,9]));m/=m.sum();d=np.zeros((K,K));W=np.ones((K,K))
    rec=[[] for _ in range(K)]
    P=rng.integers(3,12)
    for p in range(P):
        i,j=rng.integers(K,size=2)
        if rng.random()<.1:j=i
        if W[i,j]<=1e-3: continue
        amt=rng.random()**2*min(1/m[i],1/m[j]);n=60

        done=0
        while done<amt and W[i,j]>1e-3:
            h=min(amt-done,.004/max(m[i],m[j]),.02*max(W[i,j],.02))
            g,S0=dW(m,d,W,i,j);v=np.zeros((K,K));v[i,j]=v[j,i]=1
            d2=d+h/2*v;Wm=W+h/2*g;g2,S=dW(m,d2,Wm,i,j)
            for a,b in ((i,j),(j,i)):
                rec[a].append((h*m[b],b,1-S,d2[b].copy(),Wm[b].copy(),Wm[a].copy()))
                if i==j:break
            W=np.maximum(W+h*g2,0);d=d+h*v;done+=h
    x=d@m
    for i in range(K):
        r=rec[i];n=len(r)
        if n<20 or x[i]<1e-3: continue
        h=np.array([q[0] for q in r]);b=np.array([q[1] for q in r]);vv=np.array([q[2] for q in r]);D=np.array([q[3] for q in r]);Wr=np.array([q[4] for q in r]);Wi=np.array([q[5] for q in r])
        M=Wr[:,b] # M[t,s]=W_{r_t r_s}(t)
        ix=np.arange(n);L=np.maximum.outer(ix,ix);C=np.where(ix[:,None]>=ix[None,:],1-M,1-M.T)
        ka=1-x[i];U=W[i]@m
        w2=min(w2,ka*ka-U-h@C@h)
        xr=D@m;sig=(D*(1-Wi))@m
        lam=2*vv

        w3=min(w3,((1-xr)**2-(1-C)@(lam*h)).min())

        Ti=np.array([((1-C[t,:t])*h[:t]).sum()+.5*(1-C[t,t])*h[t] for t in range(n)])
        w5=min(w5,-abs(vv-(1-xr+sig-Ti)).max())

        o=np.argsort(vv);ca=np.cumsum(h[o]);cl=np.cumsum((lam*h)[o]);
        for kk in rng.integers(1,n,size=3).tolist()+[int(np.argmin(np.where(ca>.02,cl/ca**2,9e9)))]:
            e=np.zeros(n);e[o[:kk+1]]=1;f=1-e;a=ca[kk]
            if a<2e-2: continue
            Lm=cl[kk];top=vv[o[kk]]

            Ph=(1-C)@(f*h);Y=C@(e*h);yt=C@(e*h*lam);G=(1-C)@(f*h*lam)
            w6=min(w6,((1-xr)**2-(Lm-yt+G)).min())            # U_r >= Lam(e)-ytilde+Lam(f open)
            w7=min(w7,(2*top*Y*1.0001+1e-9-yt).min())          # ytilde <= 2 max_E(v) Y
            Pt=np.array([((1-C[t,:t])*(f*h)[:t]).sum() for t in range(n)]);w=(e*h)@C@(e*h);z=2*(e*h)@sig;y=2*(e*h)@xr
            y2=2*a-Lm-(a*a-w)-2*(e*h)@Pt+z
            w8=max(w8,abs(y-y2))
            g=x[i]-a-Ph;w9=min(w9,ka*ka-U-w-2*(e*h)@g)
        for _ in range(4):
            e=(rng.random(n)<rng.random()).astype(float) if rng.random()<.3 else (vv<=np.quantile(vv,rng.random())).astype(float)
            a=e@h
            if a<1e-3: continue
            z=2*(e*h)@sig;y=2*(e*h)@xr
            w1=min(w1,z-Sf(y));w4=min(w4,np.log((lam*h)@e/a**2))
print("min over runs: z-S(y) %.2e | kappa^2-U-intC %.2e | (1-x_r)^2-Lambda(open) %.2e | log Lam/a^2 %.3f | identity err %.2e"%(w1,w2,w3,w4,w5))

print("row bound split %.2e | ytilde bound %.2e | y-formula err %.2e | kappa^2-U-w-2 int e g %.2e"%(w6,w7,w8,w9))
