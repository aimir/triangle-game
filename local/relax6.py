# joint induction. H1(c): S<=1-c*t*s for (T_i(l),T_l(i)); H2(d): x_l <= 1-T_i(l)-d*x_l*T_i(l)  (=> x_l<=(1-t)/(1+d t))
# goal 1: H1 at (i,j) ; goal 2: H2 at (i,j) i.e. a=T_i(j), b=x_j with all plays of j counted
import casadi as ca, numpy as np, sys
goal=int(sys.argv[1]);c=float(sys.argv[2]);d=float(sys.argv[3]);T=int(sys.argv[4]);amin=float(sys.argv[5]);n=3;M=6;rng=np.random.default_rng(int(sys.argv[6]) if len(sys.argv)>6 else 1)
o=ca.Opti();mu=o.variable(n);F=o.variable(n);G=o.variable(n);X=o.variable(n,10);a=o.variable();b=o.variable();s=o.variable()
z=o.variable(2);zc=o.variable(M,2);da=o.variable(M,2);ta=o.variable(M,2);sg=o.variable(M,2)
fi,li,wi,fj,lj,wj,p,pp,q,qq=[X[:,h] for h in range(10)]
for v in (mu,F,G,fi,li,wi,fj,lj,wj,ta,sg,da): o.subject_to(o.bounded(0,ca.vec(v),1))
for v in (p,pp,q,qq): o.subject_to(o.bounded(0,ca.vec(v),400))
o.subject_to(ca.sum1(mu)==1);o.subject_to(a>=amin);o.subject_to(b>=amin)
o.subject_to(a+b==1-(c if goal==1 else d)*a*b)
o.subject_to(fi+li+wi<=G);o.subject_to(fj+lj+wj<=F)
S=lambda e:ca.dot(mu,e)
for h,(A,f,l,w,P,Q,H) in enumerate(((a,fi,li,wi,p,pp,F),(b,fj,lj,wj,q,qq,G))):
    if goal==2 and h==1: H=0*G;o.subject_to(z[1]==0)
    o.subject_to(o.bounded(0,z[h],1-A));o.subject_to(ca.sum1(da[:,h])==A)
    o.subject_to(l<=1-ca.exp(-P));o.subject_to(w<=1-ca.exp(-Q));o.subject_to(l+w<=1-ca.exp(-P-Q))
    o.subject_to(S(Q)<=2*z[h]);cum=0;I=0;pr=0
    for m in range(M):
        o.subject_to(o.bounded(zc[m-1,h] if m else 0,zc[m,h],z[h]))
        mid=cum+da[m,h]/2;cum=cum+da[m,h];t_=ta[m,h];s_=sg[m,h]
        o.subject_to(t_<=mid+zc[m,h]);I=I+da[m,h]*zc[m,h]
        xl=(1-t_)/(1+d*t_);pr=pr+2*da[m,h]*xl
        o.subject_to(t_+s_<=1-c*t_*s_);o.subject_to(s_<=xl)
    o.subject_to(S(P)<=pr)
    o.subject_to(S((1-H)*f)>=2*ca.dot(da[:,h],1-ta[:,h]-sg[:,h])+s*a*b)
    o.subject_to(S(l)>=2*ca.dot(da[:,h],sg[:,h])+s*a*b)
    o.subject_to(S(H*f+w)>=2*z[h]-z[h]**2-2*(A*z[h]-I)+s*a*b*(0 if goal==2 and h==1 else 1))
o.minimize(-s);o.solver('ipopt',{'print_time':0,'ipopt.print_level':0,'ipopt.sb':'yes','ipopt.max_iter':1000})
res=[]
for t in range(T):
    o.set_initial(mu,rng.dirichlet(np.ones(n)));o.set_initial(F,rng.random(n));o.set_initial(G,rng.random(n));o.set_initial(X[:,:6],rng.random((n,6))*.4);o.set_initial(X[:,6:],rng.random((n,4)))
    A=rng.choice([rng.uniform(.05,.95),amin*np.exp(2*rng.random()),1-amin*np.exp(2*rng.random())]);o.set_initial(a,A);o.set_initial(b,1-A);zz=rng.random(2)*[1-A,A];o.set_initial(z,zz);o.set_initial(zc,np.outer(np.arange(1,M+1)/M,zz));o.set_initial(da[:,0],A/M);o.set_initial(da[:,1],(1-A)/M);o.set_initial(ta,rng.random((M,2))*.5);o.set_initial(sg,rng.random((M,2))*.5);o.set_initial(s,-.3)
    try: g=o.solve().value
    except Exception: continue
    res.append((float(g(s)),float(g(a)),float(g(b)),g(z),np.c_[g(mu),g(F),g(G),g(X)],np.c_[g(da),g(ta),g(sg)]))
res.sort(key=lambda t:-t[0]);np.set_printoptions(precision=3,suppress=True,linewidth=170)
print('goal',goal,'c',c,'d',d,'solved',len(res),'top s',[round(r[0],5) for r in res[:6]])
if res:
    r=res[0];print('a %.4f b %.4f'%r[1:3],'z',r[3]);print('mu F G fi li wi fj lj wj p pp q qq');print(r[4]);print('da_i da_j tau_i tau_j sig_i sig_j');print(r[5])
