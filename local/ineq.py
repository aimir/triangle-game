# (I*) maximise  sum mu [a1 b1 - oi - oj] - (2ab - 2 a zi - 2 b zj),  a1=1-(1-oi)e^-p, b1=1-(1-oj)e^-q,
# a+b=1, sum mu p<=2a, sum mu q<=2b, sum mu oi = 2zi-zi^2, sum mu oj = 2zj-zj^2, 0<=zi<=1-a, 0<=zj<=1-b
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(0)
def pw():  # pointwise check of E* over F,G
    m=-9
    for _ in range(20000):
        oi,oj,A,B=rng.random(4);a1=oi+(1-oi)*A;b1=oj+(1-oj)*B;F=oj+(1-oj)*rng.random();G=oi+(1-oi)*rng.random()
        li=min(G-oi,(1-oi)*A);lj=min(F-oj,(1-oj)*B);E=F*li+G*lj-F*G-(1-F)*(1-G)-(1-F)*oi-(1-G)*oj
        m=max(m,E-(a1*b1-oi-oj))
    return m
print('pointwise max of E-E* (should be <=0):',pw())
n=5
def val(a,zi,zj,mu,p,q,oi,oj):
    b=1-a;a1=1-(1-oi)*np.exp(-p);b1=1-(1-oj)*np.exp(-q);return (mu*(a1*b1-oi-oj)).sum()-(2*a*b-2*a*zi-2*b*zj)
def unpack(x):
    a=1/(1+np.exp(-x[0]));b=1-a;zi=b/(1+np.exp(-x[1]));zj=a/(1+np.exp(-x[2]));mu=np.exp(x[3:3+n]);mu/=mu.sum()
    p=np.exp(x[3+n:3+2*n]);p*=2*a/(mu*p).sum();q=np.exp(x[3+2*n:3+3*n]);q*=2*b/(mu*q).sum()
    def o(y,O): # o in [0,1] with mean O : bisection on shift of logistic
        lo,hi=-60,60
        for _ in range(60):
            c=(lo+hi)/2;v=(mu/(1+np.exp(-np.clip(y+c,-50,50)))).sum()
            if v<O: lo=c
            else: hi=c
        return 1/(1+np.exp(-np.clip(y+c,-50,50)))
    return a,zi,zj,mu,p,q,o(x[3+3*n:3+4*n],2*zi-zi**2),o(x[3+4*n:3+5*n],2*zj-zj**2)
best=[]
for t in range(60):
    x=rng.normal(size=3+5*n)*np.r_[1.5,2,2,np.ones(n),np.ones(n),np.ones(n),4*np.ones(2*n)]
    r=minimize(lambda x:-val(*unpack(x)),x,method='L-BFGS-B',options=dict(maxiter=400));best.append((-r.fun,r.x))
best.sort(key=lambda t:-t[0]);np.set_printoptions(precision=4,suppress=True)
print('top values',[round(b[0],6) for b in best[:10]])
for b in best[:3]:
    u=unpack(b[1]);print('a %.4f zi %.4f zj %.4f'%u[:3]);print(np.array(u[3:]))
