# Grid tests of the case analysis in the proof of Lemma 'static' (D_proof.tex), and of S<=sqrt(2/beta) on random schedules.
import numpy as np
t0=.6**.5; s=lambda y:np.where(y<1e-3,y*y/2-y**3/6,y+np.expm1(-y))
k=np.linspace(1e-4,.9999,4001);P=t0+(1-t0)*k;R=np.minimum(k,1-k)
print("(E)  min 2P0^2(1-2/3 P0 r)      ",(2*P**2*(1-2/3*P*R)).min())
c=np.linspace(.5,1,5001);print("II   min (R tau)^2             ",(8*c*(4-3*c+c*c)/(4+c*c)**2).min())
rng=np.random.default_rng(0);n=4000000
c=rng.random(n)**rng.choice([1,2,5],n)*.5;h=rng.random(n)**rng.choice([1,3,8],n);ka=rng.random(n)
tau=4*c/(4+c*c);G=1-1.25*tau;l=2*c+(1-2*c)*h;th=np.sqrt(h*l);j=tau*G*h
kk=ka/(1-ka);ok=kk*kk>2*j;rm=np.minimum(np.sqrt(np.maximum(kk*kk-2*j,0)),tau*th);rho=rm*np.where(rng.random(n)<.5,1,rng.random(n))
q=(tau*kk+j+rho**2-t0*rho*(kk+1))/np.maximum(rho,1e-300);print("III  min (N-t0 r)/r            ",q[ok&(rho>0)].min())
u=np.sqrt(h);A=np.sqrt(tau**2*l+2*tau*G);d=np.sqrt(2*c);E=(1-t0*u*np.sqrt(l))*A+u*(G+tau*l)-t0*np.sqrt(l)
B=G+tau*l-t0*A*np.sqrt(l)-t0*(1-d);print("III  min E/sqrt(2c+h), A-t0d, B",(E/np.sqrt(2*c+h)).min(),((A-t0*d)/d).min(),B.min())
def run(beta,rng,star):
    K=rng.integers(2,6);m=np.exp(-rng.random(K)*rng.choice([1,4,9]));
    if star:m[0]=1e-6
    m/=m.sum();D=np.zeros((K,K));W=np.ones((K,K));mx=0
    for p in range(12):
        a,b=rng.integers(K,size=2)
        if star and p>rng.integers(0,8):a=0
        amt=(1 if star else rng.random())/max(m[a],m[b]) if not star else 3/m[b]*rng.random();done=0
        while done<amt and W[a,b]>1e-4:
            h=min(amt-done,.004/max(m[a],m[b]),.02*max(W[a,b],.02));v=np.zeros((K,K));v[a,b]=v[b,a]=1
            def g(D,W):
                S=(m*D[a])@W[:,b]+(m*D[b])@W[:,a];dK=(v*m)@D+(D*m)@v;x=-beta*dK*W;x[a,b]-=beta*(1-S)
                if a!=b:x[b,a]=x[a,b]
                return x,S
            g1,S=g(D,W);mx=max(mx,S);g2,_=g(D+h/2*v,W+h/2*g1);W=np.maximum(W+h*g2,0);D=D+h*v;done+=h
    return mx
rng=np.random.default_rng(1)
for beta in (2.05,2.2,2.5,3):
    print("beta",beta,"largest S at an open pair %.4f, bound %.4f"%(max(run(beta,rng,i%2) for i in range(120)),(2/beta)**.5))
