#!/usr/bin/env python3
"""check.py -- numerical test of EVERY intermediate claim of the appendix of short.tex / body.tex,
each on dense random samples of exactly the region where it is claimed.
Sampling is corner-biased: t->0 (down to 1e-12), t->1, z->0, z->D, Q->0, Q->z, y->0, y->1,
y->ymax (constraint active), and the point z=Q=D.  All quantities are computed in
cancellation-free form (A by identity (I1), R=sqrt((D-Q)(D+Q)), Lambda_2 by its series for
small arguments).  Labels refer to body.tex.  Runtime about 30 s.  Exit code 0 iff all pass.
(This is a sanity check of the written proof; the rigorous computer part is ia_check.py.)"""
import numpy as np, mpmath as mp, sys, warnings
warnings.filterwarnings('ignore')
rng=np.random.default_rng(20261229)
FAIL=[]
def report(name,ok,extra=''):
    ok=np.asarray(ok,dtype=bool); n=ok.size; bad=int((~ok).sum())
    print("%-66s %8d  %s %s"%(name,n,'ok' if bad==0 else 'FAILED (%d)'%bad,extra)); sys.stdout.flush()
    if bad or n==0: FAIL.append(name)
def u01(n):
    """corner-biased sample of [0,1]: uniform, log-clustered at 0 and at 1, and the endpoints"""
    x=rng.random(n); k=n//5
    x[:k]=10**rng.uniform(-14,0,k); x[k:2*k]=1-10**rng.uniform(-14,0,k)
    x[2*k:2*k+n//40]=0.0; x[2*k+n//40:2*k+n//20]=1.0
    rng.shuffle(x); return x
def Kof(t): return np.where(t<=1/3,np.sqrt(1+t/4),1.0)
def kap(t): return np.where(t<=1/3,t/4,0.0)
def tsample(n,tlo,thi):
    t=np.concatenate([10**rng.uniform(np.log10(tlo),np.log10(thi),n//2),tlo+(thi-tlo)*u01(n-n//2)])
    t=np.clip(t,tlo,thi)
    if tlo<=1/3<=thi: t[:n//50]=1/3          # the jump of K
    return t
def sample(n,tlo,thi,zlo=None,zhi=None):
    """(t,z,Q) with tlo<=t<=thi, zlo(t)<=z<=min(zhi(t),D), 0<Q<=z  (Q=0 allowed as a limit)"""
    t=tsample(n,tlo,thi); D=1-t
    a=np.zeros_like(t) if zlo is None else zlo(t)
    b=D if zhi is None else np.minimum(zhi(t),D)
    keep=a<=b; t,D,a,b=t[keep],D[keep],a[keep],b[keep]
    z=a+(b-a)*u01(t.size)
    tiny=rng.random(t.size)<0.1; z[tiny]=(a+(b-a)*10**rng.uniform(-12,0,t.size))[tiny]
    z=np.maximum(z,1e-200*np.maximum(b,1e-100))     # avoid subnormal numbers
    Q=z*u01(t.size)
    m=rng.random(t.size)<0.03; z[m]=b[m]; Q[m]=b[m]                       # include z=Q=D-type points
    return t,z,Q
def quant(t,z,Q):
    D=1-t; K=Kof(t); ka=kap(t); k=ka/(K+1)
    R=np.sqrt(np.maximum((D-Q)*(D+Q),0)); rho=K*R; de=D-z; Om=de/2+(D-Q)/2
    nu0=z*t+K*K*Q*Q/2-ka*z*z/2; g=2*nu0
    A=rho**2+t*t+de*(2*t-ka*(D+z))
    return dict(D=D,K=K,ka=ka,k=k,R=R,rho=rho,de=de,Om=Om,nu0=nu0,g=g,A=A)
def Lam2(g,A):
    ser=sum(g**r/r for r in range(2,16))
    return np.where(g<0.02,ser,-np.log(A)-g)
def Ufun(q,t,z):
    U1=2*z*np.maximum(q['rho']-q['Om']/q['A'],0)
    U2=np.where(q['Om']>0,t*t*np.maximum(q['rho']/np.where(q['Om']>0,q['Om'],1)-1/q['A'],0),np.inf)
    return np.minimum(U1,U2)
def ysample(t,z,q):
    ymax=np.where(q['Om']>0,np.minimum(1,t*t/np.maximum(2*z*q['Om'],1e-300)),1.0)
    y=ymax*u01(t.size)
    m=rng.random(t.size)<0.15; y[m]=ymax[m]
    return y,ymax
N=int(sys.argv[1]) if len(sys.argv)>1 else 1500000
print("== basic facts and identities (whole domain, 1e-12<t<1)")
t,z,Q=sample(N,1e-12,1-1e-12); q=quant(t,z,Q); D=q['D']; K=q['K']; ka=q['ka']; k=q['k']
report("kappa in {t/4,0}, k=K-1=kappa/(K+1), 0<=k<=t/8",(np.abs(K-1-k)<=1e-15)&(k>=0)&(k<=t/8*(1+1e-15)))
A_direct=1-q['g']
report("(I1) A=rho^2+t^2+delta(2t-kappa(D+z))  [vs 1-g, abs err 1e-13]",np.abs(q['A']-A_direct)<=1e-13)
report("(I1) consequences: 2t-kappa(D+z)>=3t/2, A>=rho^2+t^2>=t^2, nu0>=z(t-kappa z/2)>=0",
       (2*t-ka*(D+z)>=1.5*t*(1-1e-15))&(q['A']>=(q['rho']**2+t*t)*(1-1e-14))&(q['nu0']>=z*(t-ka*z/2)-1e-15)&(t-ka*z/2>=0))
report("0<=g<1, 0<A<=1",(q['g']>=0)&(q['A']>0)&(q['A']<=1+1e-15))
P1=ka*z*q['de']-k*k*z*D; P2=K*Q*Q*(K-2*z/(D+q['R']))
report("(I2) g-2z(1-rho)=P1+P2",np.abs(q['g']-2*z*(1-q['rho'])-(P1+P2))<=1e-13)
DR=D+q['R']
report("(I3) P2 = KQ^2(k+2delta/(D+R)-Q^2/(D+R)^2)",np.abs(P2-K*Q*Q*(k+2*q['de']/DR-Q*Q/DR**2))<=1e-14)
report("(I3) P2 >= 2delta Q^2/(D+R)-Q^4/(D+R)^2",P2>=2*q['de']*Q*Q/DR-Q**4/DR**2-1e-15)
report("Omega=(delta+D-Q)/2>=0; Omega=0 only at z=Q=D",(q['Om']>=0)&((q['Om']>0)|((z==D)&(Q==D))))
print("== series bounds (S)")
x=np.concatenate([10**rng.uniform(-14,0,N),rng.random(N)])*(1-1e-12)
L2x=np.where(x<0.02,sum(x**r/r for r in range(2,16)),-np.log1p(-x)-x)
report("Lambda2(x)>=x^2/2 on [0,1)",L2x>=x*x/2*(1-1e-15))
xs=np.sort(x); L2s=np.where(xs<0.02,sum(xs**r/r for r in range(2,16)),-np.log1p(-xs)-xs)
report("Lambda2 nondecreasing (sorted sample)",np.diff(L2s)>=-1e-16)
lam=(L2s/np.maximum(xs*xs,1e-300))[xs>1e-5]
report("Lambda2(x)/x^2 nondecreasing on (1e-5,1)",np.diff(lam)>=-1e-9*lam[1:])
nu=0.5*x
report("(S) L(nu)-nu=Lambda2(2nu)/2>=nu^2+4nu^3/3 on [0,1/2)",0.5*L2x>=(nu*nu+4*nu**3/3)*(1-1e-14))
print("== tangent bound (T), admissible y (constraint 2yz Omega<=t^2), 1e-8<t<1")
t,z,Q=sample(N,1e-8,1-1e-9); q=quant(t,z,Q); y,ymax=ysample(t,z,q)
W=y*z*q['Om']
diff=-np.log1p(-2*W/q['A'])-2*y*z*q['rho']+Ufun(q,t,z)      # = 2(L(nu)-P)-(Delta-U)
report("(T) 2(L(nu)-P) >= Delta-U",diff>=-1e-12*(1+np.abs(-np.log(q['A']))))
report("0<=2W<=min(2z Omega,t^2)",(W>=0)&(2*W<=2*z*q['Om']*(1+1e-15))&(2*W<=t*t*(1+1e-12)))
Delta_a=-np.log(q['A'])-2*z*(1-q['rho'])
P1=q['ka']*z*q['de']-q['k']**2*z*q['D']; P2=q['K']*Q*Q*(q['K']-2*z/(q['D']+q['R']))
report("Delta=-log A-2P0 = Lambda2(g)+P1+P2",np.abs(Delta_a-(Lam2(q['g'],q['A'])+P1+P2))<=1e-12*(1+np.abs(Delta_a)))
print("== corner z=Q=D")
t=tsample(N,1e-12,1-1e-12); D=1-t; q=quant(t,D,D)
report("corner: nu0=(1-t^2)/2, rho=0, Omega=0",(np.abs(q['nu0']-(1-t*t)/2)<=1e-15)&(q['rho']==0)&(q['Om']==0))
report("corner: -log t > 1-t",-np.log(t)>1-t)
print("== (A): z<=3t/4, all y in [0,1]")
for lo_,hi_,lab in [(1e-12,1/3,'t<=1/3'),(1/3,1-1e-12,'t>=1/3')]:
    t,z,Q=sample(N,lo_,hi_,zhi=lambda t:0.75*t); q=quant(t,z,Q); y=u01(t.size)
    D=q['D'];K=q['K'];ka=q['ka'];k=q['k']
    z=np.maximum(z,1e-300); th=Q/z
    zA=np.minimum(0.75*t,D); sig=z/zA
    nuh=t+(K*K*th*th-ka)*z/2+y*(D-z*(1+th)/2)
    kDz=np.where(ka>0,D/(3*sig*(K+1)),0.0)
    F=nuh**2+4/3*z*nuh**3+(1-y)*kDz-(1-y)*K*th*th*z/(D+q['R'])-ka/2+K*K*th*th/2-y*(1+th)/2
    nu=q['nu0']+y*z*q['Om']; P=z*(1-q['rho']*(1-y))
    m=z>1e-5
    report("(A,%s) identity: z^2 F = nu^2+4nu^3/3-(P-nu), k D/z=D/(3 sigma(K+1))"%lab,
           (np.abs(z*z*F-(nu**2+4*nu**3/3-(P-nu)))<=1e-8*z*z*(1+np.abs(F)))[m]&(np.abs(np.where(ka>0,k*D/z,0)-kDz)<=1e-12*(1+kDz))[m])
    report("(A,%s) z/(D+R) <= sigma"%lab,z/(D+q['R'])<=sig*(1+1e-15))
    report("(A,%s) F>0"%lab,F>0,"min F=%.4f"%F.min())
print("== (B): 3t/4<=z<=D, t<4/7: Delta>U")
for lo_,hi_,lab in [(1e-12,1e-4,'t<1e-4'),(1e-4,1/3,'1e-4<=t<=1/3'),(1/3,4/7,'1/3<=t<4/7')]:
    t,z,Q=sample(N,lo_,hi_,zlo=lambda t:0.75*t); q=quant(t,z,Q)
    P1=q['ka']*z*q['de']-q['k']**2*z*q['D']; P2=q['K']*Q*Q*(q['K']-2*z/(q['D']+q['R']))
    Dl=Lam2(q['g'],q['A'])+P1+P2; U=Ufun(q,t,z)
    report("(B,%s) Delta>U"%lab,Dl>U,"min (Delta-U)/(zt min(z,t))=%.3f"%((Dl-U)/(z*t*np.minimum(z,t))).min())
print("== (B), t<1e-4, hand proof")
t,z,Q=sample(N,1e-12,1e-4*(1-1e-9),zlo=lambda t:0.75*t); q=quant(t,z,Q)
D=q['D'];K=q['K'];ka=q['ka'];k=q['k'];R=q['R'];rho=q['rho'];de=q['de'];Om=q['Om'];A=q['A'];g=q['g']
P1=ka*z*de-k*k*z*D; P2=K*Q*Q*(K-2*z/(D+R)); L2=Lam2(g,A); Dl=L2+P1+P2; U=Ufun(q,t,z)
report("facts: D>0.9999, K^2<1.0001, KD<1, k<=t/8",(D>0.9999)&(K*K<1.0001)&(K*D<1)&(k<=t/8*(1+1e-15)))
c=R<=0.36
report("Case1: U<=2z rho",(U<=2*z*rho*(1+1e-15))[c])
report("Case1: delta<=D-Q=R^2/(D+Q)<=R^2/D",((de<=D-Q)&(np.abs(D-Q-R*R/(D+Q))<=1e-15)&(R*R/(D+Q)<=R*R/D*(1+1e-15)))[c])
report("Case1: A<=K^2R^2+t^2+2t delta<=R^2(K^2+2t/D)+t^2<=0.1296*1.0004+1e-8<0.1297<e^-2",
       ((A<=(K*K*R*R+t*t+2*t*de)*(1+1e-14))&(K*K*R*R+t*t+2*t*de<=(R*R*(K*K+2*t/D)+t*t)*(1+1e-14))&(K*K+2*t/D<=1.0004)&(0.1296*1.0004+1e-8<0.1297)&(0.1297<np.exp(-2)))[c])
report("Case1: Delta-U >= -log A - 2 > 0",((Dl-U>=-np.log(A)-2-1e-12)&(-np.log(A)>2))[c])
c=(R>=0.36)&(Q>=0.05); r=np.sqrt(1-Q*Q)
report("Case2: D-Q>=R^2/2>=0.0648, Omega>=(D-Q)/2>=0.0324, U<=t^2 rho/Omega<31t^2",
       ((D-Q>=R*R/2*(1-1e-15))&(R*R/2>=0.0648)&(Om>=(D-Q)/2*(1-1e-15))&(U<=t*t*rho/Om*(1+1e-15))&(t*t*rho/Om<31*t*t))[c])
report("Case2: g>=Q^2, P1>=-t^2/64, Delta>=Lambda2(Q^2)-t^2/64-Q^4/(D+R)^2",
       ((g>=Q*Q*(1-1e-15))&(P1>=-t*t/64)&(Dl>=Lam2(Q*Q,1-Q*Q)-t*t/64-Q**4/(D+R)**2-1e-15))[c])
report("Case2: r>=R>=0.36, r-R<2.8t, (1+r)-(D+R)<3.8t<=2.8t(1+r)",
       ((r>=R)&(r-R<2.8*t)&((1+r)-(D+R)<3.8*t*(1+1e-9)+1e-17)&(3.8*t<=2.8*t*(1+r)))[c])
report("Case2: Q^4/(D+R)^2 <= (1-r)^2/(1-2.8t)^2 <= (1+6t)(1-r)^2",
       ((Q**4/(D+R)**2<=(1-r)**2/(1-2.8*t)**2*(1+1e-12))&(1/(1-2.8*t)**2<=1+6*t))[c])
fr=Lam2(Q*Q,1-Q*Q)-2*(1-r)**2
report("Case2: Lambda2(Q^2)=-2log r-(1-r^2)>=2(1-r)^2, 1-r>=1/800",((fr>=-1e-15)&(1-r>=1/800*(1-1e-12)))[c])
report("Case2: final chain Delta-U >= (1-6t)(1-r)^2-t^2/64-31t^2 > 0",((Dl-U>=(1-6*t)*(1-r)**2-t*t/64-31*t*t-1e-15)&((1-6*t)*(1-r)**2-t*t/64-31*t*t>0))[c])
c=Q<=0.05; g0=z*t*(2-z/4)
report("Case3: R^2>0.9973, D+R>1.99, (D+R)^2>3.9",((R*R>0.9973)&(D+R>1.99)&((D+R)**2>3.9))[c])
report("Case3: g=g0+K^2Q^2, g0>=7zt/4",((np.abs(g-(g0+K*K*Q*Q))<=1e-15)&(g0>=1.75*z*t*(1-1e-15)))[c])
report("Case3: Lambda2(g)>=g^2/2>=49/32 z^2t^2+7/4 ztQ^2+Q^4/2",((L2>=g*g/2*(1-1e-13))&(g*g/2>=(49/32*z*z*t*t+1.75*z*t*Q*Q+Q**4/2)*(1-1e-13)))[c])
report("Case3: P2>=-Q^4/3.9>-Q^4/2, P1>=t/4 z delta - t^2 z/64",((P2>=-Q**4/3.9-1e-18)&(P1>=t/4*z*de-t*t*z/64-1e-18))[c])
report("Case3: U<=t^2(rho-Omega)_+/Omega, rho-Omega<=t/8+z/2+Q/2, Omega>0.4749",
       ((U<=t*t*np.maximum(rho-Om,0)/Om+1e-14*t*t*rho/Om)&(rho-Om<=t/8+z/2+Q/2+1e-15)&(Om>0.4749))[c])
star=49/32*z*z*t*t+1.75*z*t*Q*Q+t/4*z*de-t*t*z/64-2.106*t*t*(t/8+z/2+Q/2)
report("Case3: (*) Delta-U >= RHS(*)",(Dl-U>=star-1e-12*t*t)[c])
ca=c&(de>=12*t); cb=c&(de<12*t)
report("Case3a (delta>=12t): t/8<=z/6, negative terms<=2.48t^2z<3t^2z<=t/4 z delta",
       ((t/8<=z/6*(1+1e-15))&(t*t*z/64+2.106*t*t*(t/8+z/2+Q/2)<=2.48*t*t*z)&(3*t*t*z<=t/4*z*de*(1+1e-15)))[ca])
report("Case3b (delta<12t): z>0.9987, t/8<0.00002z, 49/32 z^2t^2>1.529zt^2",((z>0.9987)&(t/8<0.00002*z)&(49/32*z*z*t*t>1.529*z*t*t))[cb])
lb=z*t*t*(1.529-1/64-2.106*0.50002)+1.75*z*t*Q*Q-1.053*t*t*Q
report("Case3b: RHS(*) >= lb >= 0.46zt^2-(1.053t^2)^2/(7zt) >= 0.45t^2-0.17t^3 > 0",
       ((star>=lb-1e-12*t*t)&(lb>=0.46*z*t*t-(1.053*t*t)**2/(7*z*t)-1e-12*t*t)&(0.46*z*t*t-(1.053*t*t)**2/(7*z*t)>=0.45*t*t-0.17*t**3)&(0.45*t*t-0.17*t**3>0))[cb])
report("cases cover everything: R<=0.36 or Q>=0.05 or Q<=0.05",(R<=0.36)|(Q>=0.05)|(Q<=0.05))
print("== exact algebra (sympy, general K, R^2=D^2-Q^2)")
import sympy as sp
tt,zz,QQ,KK,RR,yy,th=sp.symbols('t z Q K R y theta',positive=True)
DD=1-tt; kk=KK-1; kaa=KK**2-1; de_=DD-zz; rho_=KK*RR; Om_=DD-(zz+QQ)/2
def zero(e):
    num=sp.numer(sp.together(sp.expand(e)))
    return sp.expand(sp.rem(sp.expand(num),RR**2-(DD**2-QQ**2),RR))==0
g_=2*zz*tt+KK**2*QQ**2-kaa*zz**2
P1_=kaa*zz*de_-kk**2*zz*DD; P2_=KK*QQ**2*(KK-2*zz/(DD+RR))
nu_=g_/2+yy*zz*Om_; P_=zz*(1-rho_*(1-yy))
report("sympy: (I1) 1-g = rho^2+t^2+delta(2t-kappa(D+z))",[zero(1-g_-(rho_**2+tt**2+de_*(2*tt-kaa*(DD+zz))))])
report("sympy: (I2) g-2z(1-rho) = P1+P2",[zero(g_-2*zz*(1-rho_)-P1_-P2_)])
report("sympy: (I3) P2 = KQ^2(k+2delta/(D+R)-Q^2/(D+R)^2)",[zero(P2_-KK*QQ**2*(kk+2*de_/(DD+RR)-QQ**2/(DD+RR)**2))])
report("sympy: P-nu = (1-y)z(KQ^2/(D+R)-kD)+yz(z+Q)/2-K^2Q^2/2+kappa z^2/2",[zero(P_-nu_-((1-yy)*zz*(KK*QQ**2/(DD+RR)-kk*DD)+yy*zz*(zz+QQ)/2-KK**2*QQ**2/2+kaa*zz**2/2))])
nuh_=tt+(KK**2*th**2-kaa)*zz/2+yy*(DD-zz*(1+th)/2)
F_=nuh_**2+sp.Rational(4,3)*zz*nuh_**3+(1-yy)*kk*DD/zz-(1-yy)*KK*th**2*zz/(DD+RR)-kaa/2+KK**2*th**2/2-yy*(1+th)/2
sub={QQ:th*zz}
lhs=(zz**2*F_-(nu_**2+sp.Rational(4,3)*nu_**3-(P_-nu_))).subs(sub)
num=sp.numer(sp.together(sp.expand(lhs)))
report("sympy: z^2 F = nu^2+4nu^3/3-(P-nu)  (Q=theta z)",[sp.expand(sp.rem(sp.expand(num),RR**2-(DD**2-th**2*zz**2),RR))==0])
report("sympy: corner z=Q=D: nu=(1-t^2)/2 for every K",[sp.simplify(nu_.subs({zz:DD,QQ:DD})-(1-tt**2)/2)==0])
print("== the lemma itself")
t,z,Q=sample(N,1e-4,1-1e-9); q=quant(t,z,Q); y,ymax=ysample(t,z,q)
nu=q['nu0']+y*z*q['Om']; P=z*(1-q['rho']*(1-y)); oneminus2nu=q['A']-2*y*z*q['Om']
Lnu=np.where(oneminus2nu>0,-0.5*np.log(np.maximum(oneminus2nu,1e-300)),np.inf)
m=z>1e-7
report("L(nu)>P  (float, 1e-4<=t<1, z>1e-7, admissible y)",(Lnu>P)[m],"min (L-P)/(zt min(z,t))=%.3f"%((Lnu-P)/(z*t*np.minimum(z,t)))[m].min())
report("1-2nu>=t^2 (L finite)",oneminus2nu>=t*t*(1-1e-9))
def L6(nu): return 0.5*sum((2*nu)**r/r for r in range(1,7))
report("[question 4] L_6(nu)>P with L_6 = partial sum r<=6 (numerical only)",(L6(nu)>P)[m],"min (L6-P)/(zt min(z,t))=%.3f"%((L6(nu)-P)/(z*t*np.minimum(z,t)))[m].min())
mp.mp.dps=50; res=[]; mn=mp.inf
for i in range(20000):
    tt=mp.mpf(10)**mp.mpf(rng.uniform(-12,-4)); DD=1-tt; KK=mp.sqrt(1+tt/4); ka_=tt/4
    zz=DD*mp.mpf(1-10**rng.uniform(-12,0)) if rng.random()<0.5 else tt*mp.mpf(10**rng.uniform(-6,np.log10(1/float(tt))))
    zz=min(zz,DD); w=rng.random()
    qq=mp.mpf(rng.random() if w<0.3 else (10**rng.uniform(-14,0) if w<0.65 else 1-10**rng.uniform(-14,0))); QQ=zz*qq
    if rng.random()<0.02: zz=QQ=DD
    RR=mp.sqrt((DD-QQ)*(DD+QQ)); OO=DD-(zz+QQ)/2
    ym=min(1,tt**2/(2*zz*OO)) if OO>0 else mp.mpf(1)
    yy=ym*mp.mpf(rng.choice([0.0,1.0,rng.random()]))
    nn=zz*tt+KK**2*QQ**2/2-ka_*zz**2/2+yy*zz*OO; PP=zz*(1-KK*RR*(1-yy))
    v=-mp.log(1-2*nn)/2-PP; res.append(v>0); mn=min(mn,v/(zz*tt*min(zz,tt)))
report("L(nu)>P  (mpmath 50 digits, 1e-12<t<1e-4, z from ~1e-6 t to D)",np.array(res),"min (L-P)/(zt min(z,t))=%.3f"%float(mn))
print("== rigorous interval certificate (ia_check.py), for completeness")
import subprocess
out=subprocess.run([sys.executable,'ia_check.py'],capture_output=True,text=True,cwd=__import__('os').path.dirname(__import__('os').path.abspath(__file__))).stdout
print(out.strip()); report("interval certificate ia_check.py",["ALL VERIFIED" in out])
print("\nALL CHECKS PASSED" if not FAIL else "\nFAILED: "+" | ".join(FAIL))
sys.exit(1 if FAIL else 0)
