# Same feasible set as red.py (adversary), but J replaced by a dual lower bound from an explicit test function Theta given by a RULE.
# Theta_c = 1-exp(-W_g) for cells available through segment g.  usage: dual.py n T ylo yhi seed rule kappa mu
import casadi as ca,numpy as np,sys,itertools,time
n=int(sys.argv[1]);T=float(sys.argv[2]);yl=float(sys.argv[3]);yh=float(sys.argv[4]);seed=int(sys.argv[5]);rule=sys.argv[6];kap=float(sys.argv[7]);mub=float(sys.argv[8]);cap=min(np.log(2),2/(1+yh));mub=2*np.exp(-cap)-1 if mub<0 else mub;mu0=.05
C=n;g=list(range(C));rng=np.random.default_rng(seed)
o=ca.Opti();y=o.variable(n);z=o.variable(n);om=o.variable(n);mu=o.variable(C);D=o.variable(n,C);s=o.variable(n,n)
o.subject_to(y>=1e-6);o.subject_to(o.bounded(0,z,1e4));o.subject_to(om>=0);o.subject_to(om<=z);o.subject_to(mu>=1e-9);o.subject_to(ca.vec(D)>=0);o.subject_to(ca.vec(s)>=0)
for k in range(n-1): o.subject_to(z[k]>=z[k+1])
Y=ca.sum1(y);o.subject_to(o.bounded(yl,Y,yh));O=[ca.MX(1)]*C;Pi=0;XI=[];P=[]
for k in range(n):
    e=sum(y[l] for l in range(k,n));xi=1+z[k]+e;XI.append(xi);K=0
    for l in range(k): o.subject_to(s[l,k]>=z[l]-z[k]-om[l]);K=K+y[l]*s[l,k]
    av=[c for c in range(C) if g[c]>=k]
    o.subject_to(sum(mu[c]*O[c] for c in av)<=xi**2-2*K)
    for c in range(C):
        if c not in av: o.subject_to(D[k,c]==0)
    for r in range(1,len(av)+1):
        for B in itertools.combinations(av,r): o.subject_to(sum(D[k,c]*mu[c] for c in B)**2<=sum(mu[c] for c in B))
    p=sum(D[k,c]*mu[c] for c in av);P.append(p);Pi=Pi+y[k]*p
    o.subject_to(p<=1+z[k]-om[k]+Y)
    for c in av: O[c]=O[c]*ca.exp(-2*D[k,c]*y[k])
bud=1+Y-sum(y[k]*(z[k]-om[k]) for k in range(n))
o.subject_to(Pi<=bud)
A=[sum(mu[c] for c in range(k,n)) for k in range(n)]
W=[];w=0
for k in range(n):
    x=XI[k]-y[k]/2 if rule[0]=='x' else ca.sqrt(A[k])
    w=w+kap*y[k]/x
    ww=w
    if rule[-1]=='c': ww=cap*(1-ca.exp(-w/cap))   # soft cap at ln2
    if rule[-1]=='h': ww=(w+cap-ca.sqrt((w-cap)**2+1e-4*cap**2))/2
    W.append(ww)
Th=[1-ca.exp(-q) for q in W]
J=sum(y[k]*(1+z[k]+om[k]-P[k]) for k in range(n))-sum(mu[c]*(Th[c]+(1-Th[c])*ca.log(1-Th[c])) for c in range(C))+2*sum(y[k]*D[k,c]*mu[c]*Th[c] for k in range(n) for c in range(k,n))-mub*(bud-Pi)
obj=J/(Y*Y);o.minimize(obj)
o.solver('ipopt',{'print_time':0,'ipopt.print_level':0,'ipopt.sb':'yes','ipopt.max_iter':600,'ipopt.max_cpu_time':15.,'ipopt.mu_init':mu0})
res=[];te=time.time()+T;m=0;np.set_printoptions(precision=4,suppress=True,linewidth=170);best=None
while time.time()<te:
    m+=1
    if best is not None and rng.random()<.5:
        a=rng.choice([.05,.3]);st=[np.maximum(1e-6,v*np.exp(a*rng.normal(size=v.shape))) for v in best]
    else:
        yy=rng.dirichlet(np.ones(n))*rng.uniform(yl,yh);zz=np.sort(rng.random(n)**rng.choice([1,3])*rng.choice([.1,1,5,50]))[::-1].copy();zz[-1]*=rng.choice([0,1])
        xi=1+zz+np.cumsum(yy[::-1])[::-1];nx=np.append(xi[1:]**2,0);mm=np.maximum(1e-3,xi**2-nx)*rng.uniform(.5,1)
        dd=np.zeros((n,C))
        for k in range(n):
            avm=sum(mm[c] for c in range(C) if g[c]>=k)
            for c in range(k,C): dd[k,c]=rng.uniform(.3,1)/np.sqrt(avm)
        st=[yy,zz,zz*rng.choice([0,.5]),mm,dd,np.maximum(0,zz[:,None]-zz[None,:])]
    for v,q in zip((y,z,om,mu,D,s),st): o.set_initial(v,q)
    try: G=o.solve().value
    except Exception: continue
    v=float(G(obj));f=lambda v,sh: np.array(G(v),dtype=float).reshape(sh)
    if not res or v<min(r[0] for r in res)-1e-7: best=[f(y,n),f(z,n),f(om,n),f(mu,C),f(D,(n,C)),f(s,(n,n))]
    res.append((v,G(y),G(z),G(om),G(ca.vertcat(*W)),G(ca.vertcat(*A)),float(G(J))))
res.sort(key=lambda r:r[0]);print('n',n,'Y',yl,yh,'rule',rule,kap,'mu',mub,'solved',len(res),'/',m,'min Jdual/Y^2',[round(r[0],4) for r in res[:3]])
if res and len(sys.argv)>9: r=res[0];print('  J %.5f y'%r[6],r[1],'z',r[2],'om',r[3],'W',r[4],'a',r[5])
