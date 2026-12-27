# Check 1: Lemma 'ineq', closed forms, beta threshold.
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
import numpy as np, sys
from scipy.integrate import quad
from scipy.optimize import minimize
getcontext().prec=60
S=2*np.sqrt(2)-2
def g(x,y,X): return x*(X-y)/(X*(1-y))+y*(X-x)/(X*(1-x))
# (a) closed forms, exact identity for W0 and quadrature for nu0
bad=0
for X in [F(3,4)+F(1,1000),F(77,100),F(4,5),F(8284,10000)]:
    k=(1-X)/2
    for i in range(0,101):
        x=X*i/100
        if 1-2/X*((1-k)*x-x*x/2)!=(X-x)*(1-x)/X: bad+=1
print("W0 identity: exact mismatches",bad)
w=0
for X in [0.751,0.77,0.8,0.82,0.8284]:
    k=(1-X)/2
    for fr in [0.01,0.1,0.3,0.5,0.7,0.9,0.99,0.9999]:
        x=fr*X
        I=quad(lambda s:1/(1-2/X*((1-k)*s-s*s/2)),0,x,epsabs=1e-13,epsrel=1e-13,limit=500)[0]
        w=max(w,abs(np.exp(-2*k/X*I)-(X-x)/(X*(1-x))))
print("nu0 closed form vs quadrature: max abs error %.2e"%w)
# (b) exact rational grid: strict inequality on [0,X)^2, incl. near corners/edges/critical point
worst=None;viol=0;cnt=0
Xs=[F(3,4)+F(1,10**6),F(76,100),F(78,100),F(4,5),F(82,100),F(828,1000),F(82842,100000),F(828427,10**6),F(82842712,10**8)]
for X in Xs:
    assert (X+2)**2<8
    d=1-X; sd=F(D(d.numerator)/D(d.denominator)).limit_denominator(10**30)
    sd=F(str((D(d.numerator)/D(d.denominator)).sqrt()))
    pts=[X*i/60 for i in range(60)]+[X-F(1,2**k) for k in range(3,60,4)]+[F(1,2**k) for k in range(3,60,4)]
    pts+=[1-sd+s*F(1,2**k) for k in range(5,50,5) for s in(1,-1)]+[1-sd]
    pts=[p for p in pts if 0<=p<X]
    m=None
    for x in pts:
        for y in pts:
            v=X-(x*(X-y)/(X*(1-y))+y*(X-x)/(X*(1-x))); cnt+=1
            if v<=0: viol+=1
            if m is None or v<m[0]: m=(v,x,y)
    c=1-sd; vs=X-g(c,c,X)
    print("X=%.8f min margin %.3e at (%.5f,%.5f); margin at symmetric critical pt %.3e"%(X,m[0],m[1],m[2],vs))
print("exact rational evaluations",cnt,"violations",viol)
# (c) dense float grid + local optimiser on [0,X1]^2, X1<X
rng=np.random.default_rng(0); wm=9
for X in np.r_[np.linspace(0.7501,S-1e-9,40)]:
    for gap in [1e-1,1e-2,1e-3,1e-5]:
        X1=X-gap; t=np.linspace(0,X1,801); a,b=np.meshgrid(t,t)
        G=g(a,b,X); i=np.unravel_index(G.argmax(),G.shape)
        best=G.max()
        starts=[(a[i],b[i])]+[tuple(rng.uniform(0,X1,2)) for _ in range(4)]
        for s in starts:
            r=minimize(lambda p:-g(p[0],p[1],X),s,bounds=[(0,X1)]*2,method='L-BFGS-B',options=dict(ftol=1e-16,gtol=1e-13))
            best=max(best,-r.fun)
        # boundary value x=X1,y=0 is X1 => margin is <= gap; report margin/gap
        wm=min(wm,(X-best)) if X-best<=0 else min(wm,(X-best)/min(gap,abs(X-best)+1e9))
        if X-best<=0: print("VIOLATION",X,X1,best)
        if gap in(1e-1,1e-3) and (abs(X-0.7501)<1e-6 or X>S-1e-8): print("X=%.9f X1=X-%g max=%.10f X-max=%.3e"%(X,gap,best,X-best))
# (d) intermediate steps of the proof
e=0; pm=0
for X in np.linspace(0.7501,S-1e-9,60):
    d=1-X; t=np.exp(np.linspace(np.log(np.sqrt(d)),-np.log(np.sqrt(d)),2001)) # A/B
    # (1-t^2 z)(1-z)=d, z=B^2, smaller root
    z=((1+t*t)-np.sqrt((1+t*t)**2-4*t*t*(1-d)))/(2*t*t)
    P=t*z; k=np.argmax(P); e+=(np.diff(P[:1001])<=0).sum()+(np.diff(P[1000:])>=0).sum()
    e+=(P.max()>1-np.sqrt(d)+1e-12); Fp=1-d+P*P-2*np.sqrt(d)*P
    e+=(Fp>=(1-d)**2).sum(); e+=abs(Fp[0]-(1-d)*z[0])>1e-12; e+= z[0]>=1-d
print("proof intermediate-step failures",e)
# (e) threshold in beta: feasible iff some X>2/beta with sup over [0,X)^2 interior critical value <X
two=D(2)
def margin(X): # X - value at symmetric critical point x=y=1-sqrt(1-X)
    s=(1-X).sqrt(); c=1-s
    return X-2*c*(X-c)/(X*(1-c))
for e10 in [2,4,8,16,30]:
    for sg in (1,-1):
        beta=1+two.sqrt()+sg*D(10)**-e10
        lo=2/beta; Xg=[lo+(1-lo)*D(i)/D(4000) for i in range(1,4000)]+[lo+D(10)**-(j) for j in range(2,50)]
        ok=[X for X in Xg if 0<X<1 and margin(X)>0]
        print("beta=1+sqrt2%+.0e feasible X found: %s"%(sg*10.0**-e10,bool(ok)))
