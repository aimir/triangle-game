# One-vertex problem for (D_c): sqrt|A| >= psi(x(A)), psi(x)=x+c x(1-x).
# plays m=1..M in time order, group g[m] in {A,Z}; dx_m; symmetric w[m,m'] in [0,1] (openness between partners at the later play)
# tau_m=sum_{m'<m} dx w + dx_m w_mm/2 ; hat_m=sum_all dx w ; x_r<=1-psi(hat_m); sig<=1-psi(hat), sig+tau<=1
# closures: free 2dx(1-tau-sig), forced 2dx sig ; L_Q<=1-exp(-P_Q) for Q=A,Z,all ; prefix closures <=1
# minimise free_A - psi(x)^2 (normalised by x^2(1-x)) ; want >0
import casadi as ca, numpy as np, sys, itertools
c=float(sys.argv[1]);pat=sys.argv[2];T=int(sys.argv[3]);xl=float(sys.argv[4]);xh=float(sys.argv[5]);norm=int(sys.argv[6]) if len(sys.argv)>6 else 1
M=len(pat);rng=np.random.default_rng(3);psi=lambda x:x+c*x*(1-x)
o=ca.Opti();dx=o.variable(M);sg=o.variable(M);W=o.variable(M*(M+1)//2);idx={}
for k,(i,j) in enumerate(itertools.combinations_with_replacement(range(M),2)): idx[i,j]=idx[j,i]=k
o.subject_to(o.bounded(0,dx,1));o.subject_to(o.bounded(0,sg,1));o.subject_to(o.bounded(0,W,1));o.subject_to(ca.sum1(dx)<=1)
A=[m for m in range(M) if pat[m]=='A'];Z=[m for m in range(M) if pat[m]=='Z'];x=sum(dx[m] for m in A)
o.subject_to(o.bounded(xl,x,xh));tot=0;lev=0;us=[];fr=[];fo=[];pr=[]
for m in range(M):
    us.append(1-tot)
    tau=sum(dx[k]*W[idx[k,m]] for k in range(m))+dx[m]*W[idx[m,m]]/2;hat=sum(dx[k]*W[idx[k,m]] for k in range(M))
    xr=1-psi(hat);o.subject_to(sg[m]<=xr);gg=lambda y:y;o.subject_to(sg[m]<=1-lev-dx[m]/2);o.subject_to(sg[m]**2<=us[m]+1e-9);lev=lev+dx[m];o.subject_to(sg[m]+tau<=1)
    fr.append(2*dx[m]*(1-tau-sg[m]));fo.append(2*dx[m]*sg[m]);pr.append(2*dx[m]*xr);tot=tot+fr[-1]+fo[-1];o.subject_to(tot<=1)
for s0 in range(M):
    for Q0 in (A,Z,list(range(M))):
        Q=[m for m in Q0 if m>=s0]
        if Q and (Q[0]==s0): o.subject_to(sum(fo[m] for m in Q)<=(us[s0]+1e-9)*(1-ca.exp(-sum(pr[m] for m in Q)/(us[s0]+1e-9))))
fa=sum(fr[m] for m in A);obj=(fa-psi(x)**2)
o.minimize(obj/(x*x*(1-x)) if norm else obj)
o.solver('ipopt',{'print_time':0,'ipopt.print_level':0,'ipopt.sb':'yes','ipopt.max_iter':1500})
res=[]
for t in range(T):
    s=rng.random(M)**rng.choice([1,4]);s*=rng.choice([.5,.9,.999])/s.sum();o.set_initial(dx,s);o.set_initial(sg,rng.random(M)*rng.choice([.3,1]));o.set_initial(W,rng.choice([rng.random(),0,1])*.96+.02+0*rng.random(len(idx.values()) and M*(M+1)//2) if rng.random()<.5 else rng.random(M*(M+1)//2))
    try: g=o.solve().value
    except Exception: continue
    ww=np.array([[g(W)[idx[i,j]] for j in range(M)] for i in range(M)]) if M>1 else g(W)
    res.append((float(g(obj/(x*x*(1-x)))),float(g(x)),float(g(fa)),g(dx),g(sg),ww,float(g(tot))))
res.sort(key=lambda t:t[0] if norm else t[0]);np.set_printoptions(precision=3,suppress=True,linewidth=160)
print('c',c,pat,'solved',len(res),'min',[round(r[0],4) for r in res[:5]])
if res: r=res[0];print(' x %.4f free_A %.4f x^2 %.4f tot %.4f'%(r[1],r[2],r[1]**2,r[6]),'dx',r[3],'sig',r[4]);print(r[5])
