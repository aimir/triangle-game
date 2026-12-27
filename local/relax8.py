# linked relaxation. For x in {i,j}: D[m,r]=density played on atom r in time segment m; tau,sig per (m,r).
# free closure on atom r: phi_r=sum_m 2D(1-tau-sig); forced total: sum mu L = sum mu D 2 sig, L<=1-exp(-P), sum mu P<=sum mu D 2 xl
# G>=phi_i+L_i, F>=phi_j+L_j ; a=sum mu D_i(1-F), b=sum mu D_j(1-G)
# maximise (a+b-1)/(ab) [goal 1] or (a+x_j-1)/(a x_j) [goal 2] ; want < -c resp. < -d
import casadi as ca, numpy as np, sys
DM=float(sys.argv[10]) if len(sys.argv)>10 else 60
lo=float(sys.argv[11]) if len(sys.argv)>11 else 0
goal=int(sys.argv[1]);c=float(sys.argv[2]);d=float(sys.argv[3]);T=int(sys.argv[4]);amin=float(sys.argv[5]);n=int(sys.argv[6]);M=int(sys.argv[7]);rng=np.random.default_rng(int(sys.argv[8]))
o=ca.Opti();mu=o.variable(n);F=o.variable(n);G=o.variable(n);tot=[]
for v in (mu,F,G): o.subject_to(o.bounded(0,v,1))
o.subject_to(ca.sum1(mu)==1);V=[]
for h,(Z) in enumerate((G,F)):
    D=o.variable(M,n);t=o.variable(M,n);s=o.variable(M,n);L=o.variable(n);P=o.variable(n)
    o.subject_to(o.bounded(0,ca.vec(D),DM));o.subject_to(o.bounded(0,ca.vec(t),1));o.subject_to(o.bounded(0,ca.vec(s),1));o.subject_to(o.bounded(0,L,1));o.subject_to(o.bounded(0,P,DM))
    xl=(1-t)/(1+d*t)
    o.subject_to(ca.vec(t+s+c*t*s)<=1);o.subject_to(ca.vec(s-xl)<=0)
    cum=0
    for m in range(M):
        dx=D[m,:]@mu;o.subject_to(ca.vec(t[m,:])<=cum+dx/2);cum=cum+dx
    o.subject_to(cum<=1)
    phi=ca.sum1(2*D*(1-t-s)).T
    o.subject_to(ca.dot(mu,L)==ca.sum1(2*D*s)@mu);o.subject_to(L<=1-ca.exp(-P));o.subject_to(ca.dot(mu,P)<=ca.sum1(2*D*xl)@mu)
    o.subject_to(phi+L<=Z);V.append((D,t,s,L,P,cum,phi))
a=ca.dot(mu,ca.sum1(V[0][0]).T*(1-F));b=ca.dot(mu,ca.sum1(V[1][0]).T*(1-G)) if goal==1 else V[1][5]
o.subject_to(a>=amin);o.subject_to(b>=amin);obj=(a+b-1)/(a*b)
if len(sys.argv)>9 and sys.argv[9]=='S': obj=a+b
if lo>0: o.subject_to(a>=lo);o.subject_to(b>=lo)
o.minimize(-obj);o.solver('ipopt',{'print_time':0,'ipopt.print_level':0,'ipopt.sb':'yes','ipopt.max_iter':1500})
res=[]
for k in range(T):
    o.set_initial(mu,rng.dirichlet(np.ones(n)));o.set_initial(F,rng.random(n));o.set_initial(G,rng.random(n))
    for h in range(2):
        D,t,s,L,P=V[h][:5];o.set_initial(D,rng.random((M,n))*rng.choice([.1,.5])/M*2);o.set_initial(t,rng.random((M,n))*.3);o.set_initial(s,rng.random((M,n))*.6);o.set_initial(L,rng.random(n)*.4);o.set_initial(P,rng.random(n))
    try: g=o.solve().value
    except Exception: continue
    res.append((float(g(obj)),float(g(a)),float(g(b)),float(g(V[0][5])),float(g(V[1][5])),np.c_[g(mu),g(F),g(G),g(V[0][6]),g(V[0][3]),g(V[0][4]),g(V[1][6]),g(V[1][3]),g(V[1][4])],[g(V[h][k]) for h in range(2) for k in range(3)]))
res.sort(key=lambda t:-t[0]);np.set_printoptions(precision=3,suppress=True,linewidth=170)
print('goal',goal,'c',c,'d',d,'n',n,'M',M,'solved',len(res),'top',[round(r[0],4) for r in res[:6]])
if res:
    r=res[0];print('a %.4f b %.4f xi %.4f xj %.4f'%r[1:5]);print('mu F G phi_i L_i P_i phi_j L_j P_j');print(r[5]);
    for nm,x in zip(('Di','taui','sigi','Dj','tauj','sigj'),r[6]): print(nm,x.tolist() if x.size<2 else np.round(x,2).tolist())
