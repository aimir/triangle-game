# Relaxed finite problem behind S_ij<1 at beta=2 (fluid, local Breaker).
# atoms r: mass mu; G=closed at i, F=closed at j; G>=phi_i+lam_i+om_i ; lam=useful forced, om=useless forced
import casadi as ca, numpy as np, sys
n=int(sys.argv[1]);T=int(sys.argv[2]);sep=int(sys.argv[3]);rng=np.random.default_rng(int(sys.argv[4]) if len(sys.argv)>4 else 0)
amin=float(sys.argv[5]) if len(sys.argv)>5 else 0.02
o=ca.Opti()
mu=o.variable(n);F=o.variable(n);G=o.variable(n);X=o.variable(n,10);a=o.variable();zi=o.variable();zj=o.variable();s=o.variable()
Ii=o.variable();Ij=o.variable()
fi,li,wi,fj,lj,wj,p,pp,q,qq=[X[:,k] for k in range(10)]
b=1-a
for v in (mu,F,G,fi,li,wi,fj,lj,wj): o.subject_to(o.bounded(0,ca.vec(v),1))
for v in (p,pp,q,qq): o.subject_to(o.bounded(0,ca.vec(v),400))
o.subject_to(ca.sum1(mu)==1);o.subject_to(o.bounded(amin,a,1-amin));o.subject_to(o.bounded(0,zi,1-a));o.subject_to(o.bounded(0,zj,a))
o.subject_to(o.bounded(0,Ii,a*zi));o.subject_to(o.bounded(0,Ij,b*zj))
o.subject_to(fi+li+wi<=G);o.subject_to(fj+lj+wj<=F)
for l,w,P,Q in ((li,wi,p,pp),(lj,wj,q,qq)):
    o.subject_to(l<=1-ca.exp(-P));o.subject_to(w<=1-ca.exp(-Q));o.subject_to(l+w<=1-ca.exp(-P-Q))
S=lambda e:ca.dot(mu,e)
o.subject_to(S(p)<=2*a);o.subject_to(S(pp)<=2*zi);o.subject_to(S(q)<=2*b);o.subject_to(S(qq)<=2*zj)
ui=S((1-F)*fi+li)-(2*a-a*a-2*Ii);uj=S((1-G)*fj+lj)-(2*b-b*b-2*Ij)
vi=S(F*fi+wi)-(2*zi-zi**2-2*(a*zi-Ii));vj=S(G*fj+wj)-(2*zj-zj**2-2*(b*zj-Ij))
if sep: o.subject_to(ui>=s);o.subject_to(uj>=s)
else: o.subject_to(ui+uj>=2*s)
o.subject_to(vi>=s);o.subject_to(vj>=s)
o.minimize(-s)
o.solver('ipopt',{'print_time':0,'ipopt.print_level':0,'ipopt.sb':'yes','ipopt.max_iter':800})
res=[]
for t in range(T):
    o.set_initial(mu,rng.dirichlet(np.ones(n)));o.set_initial(F,rng.random(n));o.set_initial(G,rng.random(n));o.set_initial(X[:,:6],rng.random((n,6))*.4);o.set_initial(X[:,6:],rng.random((n,4)))
    A=rng.uniform(amin,1-amin);o.set_initial(a,A);o.set_initial(zi,rng.random()*(1-A));o.set_initial(zj,rng.random()*A);o.set_initial(Ii,.01);o.set_initial(Ij,.01);o.set_initial(s,-.3)
    try: r=o.solve();g=r.value
    except Exception: continue
    res.append((float(g(s)),float(g(a)),float(g(zi)),float(g(zj)),float(g(Ii)),float(g(Ij)),np.c_[g(mu),g(F),g(G),g(X)]))
res.sort(key=lambda t:-t[0]);np.set_printoptions(precision=3,suppress=True,linewidth=170)
print('n',n,'sep',sep,'solved',len(res),'top s',[round(r[0],5) for r in res[:8]])
for r in res[:2]: print('a %.4f zi %.4f zj %.4f Ii %.4f Ij %.4f'%r[1:6]);print('mu F G fi li wi fj lj wj p pp q qq');print(r[6])
