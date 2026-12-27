# Reduced problem (W eliminated), scale zeta=1.  E consists of n segments (time order); segment k has length y_k and z_k = length of plays outside E after it.
# xi_k = 1 + z_k + (E-length from segment k on).  om_k = part of z_k open to the partner.
# J = sum y_k (1+z_k+om_k) - sum_c mu_c [ 2*forced-share: O_c(1-exp(-2 d_kc y_k)) - d_kc y_k ]  ; want J>=0.
# Constraints: (2) level of d_k on unions of cells <= sqrt(mass); open mass before segment k <= xi_k^2-2K_k, K_k>=sum_{l<k} y_l (z_l-z_k-om_l)_+ ;
#   also after segment k; cells may be dropped between segments (cell c is available up to segment g(c)).
#   (3) sum y_k p_k <= 1+y - sum y_k(z_k-om_k),  p_k <= 1+z_k-om_k+y.
import casadi as ca,numpy as np,sys,itertools,time
n=int(sys.argv[1]);per=int(sys.argv[2]);T=float(sys.argv[3]);yl=float(sys.argv[4]);yh=float(sys.argv[5]);seed=int(sys.argv[6]);use3=int(sys.argv[7]) if len(sys.argv)>7 else 1;mu0=float(sys.argv[8]) if len(sys.argv)>8 else .1
C=n*per;g=[c//per for c in range(C)];rng=np.random.default_rng(seed)
o=ca.Opti();y=o.variable(n);z=o.variable(n);om=o.variable(n);mu=o.variable(C);D=o.variable(n,C);s=o.variable(n,n)
o.subject_to(y>=1e-6);o.subject_to(o.bounded(0,z,1e4));o.subject_to(om>=0);o.subject_to(om<=z);o.subject_to(mu>=1e-9);o.subject_to(ca.vec(D)>=0);o.subject_to(ca.vec(s)>=0)
for k in range(n-1): o.subject_to(z[k]>=z[k+1])
Y=ca.sum1(y);o.subject_to(o.bounded(yl,Y,yh));O=[ca.MX(1)]*C;h=0;Pi=0
for k in range(n):
    e=sum(y[l] for l in range(k,n));xi=1+z[k]+e;K=0
    for l in range(k): o.subject_to(s[l,k]>=z[l]-z[k]-om[l]);K=K+y[l]*s[l,k]
    av=[c for c in range(C) if g[c]>=k]
    o.subject_to(sum(mu[c]*O[c] for c in av)<=xi**2-2*K)
    for c in range(C):
        if c not in av: o.subject_to(D[k,c]==0)
    for r in range(1,len(av)+1):
        for B in itertools.combinations(av,r): o.subject_to(sum(D[k,c]*mu[c] for c in B)**2<=sum(mu[c] for c in B))
    p=sum(D[k,c]*mu[c] for c in av);Pi=Pi+y[k]*p
    if use3: o.subject_to(p<=1+z[k]-om[k]+Y)
    for c in av: ex=ca.exp(-2*D[k,c]*y[k]);h=h+mu[c]*O[c]*(1-ex);O[c]=O[c]*ex
    h=h-y[k]*p;last=[c for c in av if g[c]>k] if k<n-1 else []
if use3: o.subject_to(Pi<=1+Y-sum(y[k]*(z[k]-om[k]) for k in range(n)))
J=sum(y[k]*(1+z[k]+om[k]) for k in range(n))-h;obj=J/(Y*Y);o.minimize(obj)
o.solver('ipopt',{'print_time':0,'ipopt.print_level':0,'ipopt.sb':'yes','ipopt.max_iter':800,'ipopt.max_cpu_time':20.,'ipopt.mu_init':mu0})
res=[];te=time.time()+T;m=0;np.set_printoptions(precision=4,suppress=True,linewidth=170);best=None
while time.time()<te:
    m+=1
    if best is not None and rng.random()<.5:
        a=rng.choice([.05,.3]);st=[np.maximum(1e-6,v*np.exp(a*rng.normal(size=v.shape))) for v in best]
    else:
        yy=rng.dirichlet(np.ones(n))*rng.uniform(yl,yh);zz=np.sort(rng.random(n)**rng.choice([1,3])*rng.choice([.1,1,5,50]))[::-1].copy();zz[-1]*=rng.choice([0,1])
        xi=1+zz+np.cumsum(yy[::-1])[::-1];nx=np.append(xi[1:]**2,0);mm=np.repeat(np.maximum(1e-3,xi**2-nx)/per,per)*rng.uniform(.5,1)
        dd=np.zeros((n,C))
        for k in range(n):
            avm=sum(mm[c] for c in range(C) if g[c]>=k)
            for c in range(C):
                if g[c]>=k: dd[k,c]=rng.uniform(.3,1)/np.sqrt(avm)
        st=[yy,zz,zz*rng.choice([0,.5]),mm,dd,np.maximum(0,zz[:,None]-zz[None,:])]
    for v,q in zip((y,z,om,mu,D,s),st): o.set_initial(v,q)
    try: G=o.solve().value
    except Exception: continue
    v=float(G(obj));f=lambda v,sh: np.array(G(v),dtype=float).reshape(sh)
    if not res or v<min(r[0] for r in res)-1e-7: best=[f(y,n),f(z,n),f(om,n),f(mu,C),f(D,(n,C)),f(s,(n,n))]
    res.append((v,G(y),G(z),G(om),G(mu),f(D,(n,C)),float(G(J))))
res.sort(key=lambda r:r[0]);print('n',n,'per',per,'Y in',yl,yh,'use3',use3,'starts',m,'solved',len(res),'min J/Y^2',[round(r[0],4) for r in res[:5]])
if res: r=res[0];print('  J %.5f y'%r[6],r[1],'z',r[2],'om',r[3],'mu',r[4]);print('  D',str(r[5]).replace('\n','\n    '))
if res and len(sys.argv)>9:
    r=res[0];yy=np.array(r[1]).ravel();DD=r[5];mm=np.array(r[4]).ravel();zz=np.array(r[2]).ravel()
    xi=1+zz+np.cumsum(yy[::-1])[::-1]
    print('  xi',xi,'xi^2',xi**2);print('  p_k/xi_k',(DD@mm)/xi)
    print('  W(cell)=2D total',2*(yy[:,None]*DD).sum(0),' int 1/xi up to drop',np.cumsum(yy/xi));print('  int z',(yy*zz).sum())
