# induction test: assume Q_k : 2t-t^2+2s-s^2 <= 1+k t s for (T_i(l),T_l(i)) at every useful play; is Q_k at the pair (i,j) forced?
import casadi as ca, numpy as np, sys
k=float(sys.argv[1]);useless=int(sys.argv[2]);T=int(sys.argv[3]);n=3;M=6;amin=float(sys.argv[4]) if len(sys.argv)>4 else .02
rng=np.random.default_rng(1)
o=ca.Opti();mu=o.variable(n);F=o.variable(n);G=o.variable(n);X=o.variable(n,10);a=o.variable();b=o.variable();s=o.variable()
z=o.variable(2);zc=o.variable(M,2);da=o.variable(M,2);ta=o.variable(M,2);sg=o.variable(M,2)
fi,li,wi,fj,lj,wj,p,pp,q,qq=[X[:,c] for c in range(10)]
for v in (mu,F,G,fi,li,wi,fj,lj,wj,ta,sg,da): o.subject_to(o.bounded(0,ca.vec(v),1))
for v in (p,pp,q,qq): o.subject_to(o.bounded(0,ca.vec(v),400))
o.subject_to(ca.sum1(mu)==1);o.subject_to(a>=amin);o.subject_to(b>=amin);o.subject_to(a+b<=1)
o.subject_to(a+b==1-k*a*b)
o.subject_to(fi+li+wi<=G);o.subject_to(fj+lj+wj<=F)
S=lambda e:ca.dot(mu,e)
for c,(A,f,l,w,P,Q,H) in enumerate(((a,fi,li,wi,p,pp,F),(b,fj,lj,wj,q,qq,G))):
    o.subject_to(o.bounded(0,z[c],1-A));o.subject_to(ca.sum1(da[:,c])==A)
    o.subject_to(l<=1-ca.exp(-P));o.subject_to(w<=1-ca.exp(-Q));o.subject_to(l+w<=1-ca.exp(-P-Q))
    o.subject_to(S(Q)<=2*z[c])
    cum=0;I=0
    for m in range(M): o.subject_to(o.bounded(zc[m-1,c] if m else 0,zc[m,c],z[c]))
    for m in range(M):
        mid=cum+da[m,c]/2;cum=cum+da[m,c];t_=ta[m,c];s_=sg[m,c]
        o.subject_to(t_<=mid+zc[m,c]);I=I+da[m,c]*zc[m,c];o.subject_to(t_+s_<=1);o.subject_to(t_+s_<=1-k*t_*s_)
    o.subject_to(S(P)<=2*A*PB if False else S(P)<=2*A)
    o.subject_to(S((1-H)*f)>=2*ca.dot(da[:,c],1-ta[:,c]-sg[:,c])+s*a*b)
    o.subject_to(S(l)>=2*ca.dot(da[:,c],sg[:,c])+s*a*b)
    if useless: o.subject_to(S(H*f+w)>=2*z[c]-z[c]**2-2*(A*z[c]-I)+s*a*b)
o.minimize(-s);o.solver('ipopt',{'print_time':0,'ipopt.print_level':0,'ipopt.sb':'yes','ipopt.max_iter':1000})
res=[]
for t in range(T):
    o.set_initial(mu,rng.dirichlet(np.ones(n)));o.set_initial(F,rng.random(n));o.set_initial(G,rng.random(n));o.set_initial(X[:,:6],rng.random((n,6))*.4);o.set_initial(X[:,6:],rng.random((n,4)))
    A=rng.choice([rng.uniform(.05,.95),amin*np.exp(2*rng.random()),1-amin*np.exp(2*rng.random())]);o.set_initial(a,A);o.set_initial(b,1-A);o.set_initial(z,rng.random(2)*[1-A,A]);o.set_initial(da[:,0],A/M);o.set_initial(da[:,1],(1-A)/M);o.set_initial(ta,rng.random((M,2))*.5);o.set_initial(sg,rng.random((M,2))*.5);o.set_initial(s,-.3)
    try: g=o.solve().value
    except Exception: continue
    res.append((float(g(s)),float(g(a)),float(g(b)),g(z),np.c_[g(mu),g(F),g(G),g(X)],np.c_[g(da),g(ta),g(sg)]))
res.sort(key=lambda t:-t[0]);np.set_printoptions(precision=3,suppress=True,linewidth=170)
print('k',k,'useless',useless,'solved',len(res),'top s',[round(r[0],5) for r in res[:6]])
if res:
    r=res[0];print('a %.4f b %.4f'%r[1:3],'z',r[3]);print('mu F G fi li wi fj lj wj p pp q qq');print(r[4]);print('da_i da_j tau_i tau_j sig_i sig_j');print(r[5])
