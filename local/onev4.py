# One-vertex problem for (D) at beta=2, version 4: partners get density profiles on cells.
# Vertex j plays segments k=1..N in time order, pattern letter A or Z; segment k has length y_k and partner type k (mass M_k).
# Cells: the N partner types and H host cells, total mass 1. D[k,c]>=0 = density of type k to cell c at time k.
# State O_c = part of cell c still open to j.  During segment k: dO_c=-2 D[k,c] O_c dt (forced), and own cell: -2(1-S)dt (free),
# S = sum_c D[k,c] O_c + sum_{l<k} W_kl y_l + W_kk t.
# Constraints: S<=1, O>=0; (D) for type k on unions of cells; level_k<=1-sqrt(sum_l M_l W_kl) and <=1-sum_l y_l W_kl;
# W_kl<=exp(-2 kappa_kl); 1-W_kl<=2 kappa_kl+2 D[l,k]; (D) for a vertex of cell c on unions of partner types.
# Minimise free_A/x^2 with x = length of the A segments.  (D) for the set A says this is >=1.
import casadi as ca, numpy as np, sys, itertools, time
pat=sys.argv[1];H=int(sys.argv[2]);seed=int(sys.argv[3]);T=float(sys.argv[4]);xl=float(sys.argv[5]);xh=float(sys.argv[6]);sub=int(sys.argv[7]) if len(sys.argv)>7 else 3
off=set(sys.argv[8].split(',')) if len(sys.argv)>8 else set()
N=len(pat);C=N+H;rng=np.random.default_rng(seed)
o=ca.Opti();y=o.variable(N);M=o.variable(C);D=o.variable(N,C);W=o.variable(N*(N+1)//2);ix={}
for q,(i,j) in enumerate(itertools.combinations_with_replacement(range(N),2)): ix[i,j]=ix[j,i]=q
w=lambda i,j:W[ix[i,j]]
o.subject_to(o.bounded(0,y,1));o.subject_to(o.bounded(1e-7,M,1));o.subject_to(o.bounded(0,ca.vec(D),1e4));o.subject_to(o.bounded(0,W,1));o.subject_to(ca.sum1(M)<=1);o.subject_to(ca.sum1(y)<=1)
A=[k for k in range(N) if pat[k]=='A'];x=sum(y[k] for k in A);o.subject_to(o.bounded(xl,x,xh))
O=M;free=[]
for k in range(N):
    base=sum((w(l,k)*y[l] for l in range(k)),ca.MX(0));e=ca.DM.zeros(C);e[k]=1;d=D[k,:].T;fr=0;h=y[k]/sub
    def rhs(OO,t): S=ca.dot(d,OO)+base+w(k,k)*t;return -2*d*OO-2*(1-S)*e,2*(1-S),S
    for s in range(sub):
        t0=h*s
        a,fa,Sa=rhs(O,t0);b,fb,_=rhs(O+h/2*a,t0+h/2);c,fc,_=rhs(O+h/2*b,t0+h/2);g,fg,_=rhs(O+h*c,t0+h)
        o.subject_to(Sa<=1);O=O+h/6*(a+2*b+2*c+g);fr=fr+h/6*(fa+2*fb+2*fc+fg)
    o.subject_to(O>=0);o.subject_to(rhs(O,y[k])[2]<=1);free.append(fr)
eps=1e-9
for k in range(N):
    lev=ca.dot(D[k,:].T,M)
    if 'I1' not in off: o.subject_to((1-lev)**2>=sum(M[l]*w(k,l) for l in range(N)))
    o.subject_to(lev<=1-sum(y[l]*w(k,l) for l in range(N)))
    if 'Dr' not in off:
        for r in range(1,C+1):
            for B in itertools.combinations(range(C),r): o.subject_to(sum(D[k,c]*M[c] for c in B)**2<=sum(M[c] for c in B)+eps)
    for l in range(k,N):
        kap=ca.sum1(D[k,:].T*D[l,:].T*M)
        if 'K' not in off: o.subject_to(w(k,l)<=ca.exp(-2*kap))
        if 'C' not in off: o.subject_to(1-w(k,l)<=2*kap+2*D[l,k])
    for l in range(k+1,N): o.subject_to(D[l,k]>=D[k,l])
if 'Ds' not in off:
    for c in range(C):
        for r in range(1,N+1):
            for B in itertools.combinations(range(N),r): o.subject_to(sum(D[k,c]*M[k] for k in B)**2<=sum(M[k] for k in B)+eps)
fcl=float(sys.argv[9]) if len(sys.argv)>9 else 0
CE=sum(y[k]*y[l]*(1-w(k,l))*(1 if k<l else .5) for k in A for l in A if k<=l)
if fcl>0: o.subject_to(CE>=fcl*x*x/2)
fa=sum(free[k] for k in A);obj=fa/(x*x+1e-9);o.minimize(obj)
o.solver('ipopt',{'print_time':0,'ipopt.print_level':0,'ipopt.sb':'yes','ipopt.max_iter':600,'ipopt.mu_init':float(__import__('os').environ.get('MU','0.1')),'ipopt.bound_push':1e-6,'ipopt.bound_frac':1e-6,'ipopt.max_cpu_time':25.})
res=[];te=time.time()+T;n=0;np.set_printoptions(precision=4,suppress=True,linewidth=170)
best=None
def tie():
    # star: Z plays then A plays, everything open; x random
    yy=rng.random(N)*.02+1e-3
    X=rng.uniform(xl,min(xh,.97));zi=[k for k in range(N) if pat[k]=='Z'];ai=A
    if zi:
        a1=rng.choice(ai) if rng.random()<.5 else ai[-1];z1=rng.choice(zi)
        yy*=min(1,.05*X/.02);yy[a1]=X*.97;yy[z1]=max(1e-3,(1-X)*.97)
    else: yy[ai]=X/len(ai)
    lev=0;m=np.zeros(C)
    for k in range(N): m[k]=max(1e-4,2*yy[k]*(1-lev)-yy[k]**2);lev+=yy[k]
    m[N:]=1e-3+rng.random(H)*.02;m/=max(1,m.sum())
    return yy,m,rng.random((N,C))*rng.choice([1e-3,.05,.5]),np.ones(N*(N+1)//2)*.98
def two():
    # blocks: xi at each A block, partners tight on the open region, Z plays after an A block closed to it
    yy=np.zeros(N);xi=1.0;X=rng.uniform(xl,xh);nA=len(A);cuts=rng.dirichlet(np.ones(nA))*X
    rest=(1-X)*rng.choice([1,1,.97,.9,.7]);zi=[k for k in range(N) if pat[k]=='Z'];zz=rng.dirichlet(np.ones(len(zi))*rng.choice([.5,2]))*rest if zi else []
    for a,k in enumerate(A): yy[k]=cuts[a]
    for a,k in enumerate(zi): yy[k]=zz[a]
    m=np.zeros(C);xs=1-np.concatenate([[0],np.cumsum(yy)]);
    for k in range(N): m[k]=max(1e-5,(xs[k]**2-xs[k+1]**2)*(1 if pat[k]=='Z' else rng.uniform(.2,1)))
    m[N:]=max(1e-3,xs[N]**2)/H;m/=max(1,m.sum());ww=np.ones(N*(N+1)//2)*.97;dd=np.zeros((N,C));q=rng.choice([.5,.9,1,1])
    for k in A:
        reg=np.array([1. if c>=N or c>k else 0. for c in range(C)]);mass=(reg*m).sum()+1e-9;prof=reg*rng.random(C)**rng.choice([0,1]);prof/=(prof*m).sum()+1e-9
        dd[k]=prof*q*np.sqrt(mass)*.95
        for l in range(k+1,N): ww[ix[k,l]]=.05
        ww[ix[k,k]]=.1
    return yy+1e-4,m,dd+1e-4,ww
while time.time()<te:
    n+=1;u=rng.random()
    if best is not None and u<.5:
        amp=rng.choice([.02,.1,.4]);q=lambda v:np.maximum(1e-6,v*np.exp(amp*rng.normal(size=v.shape))+amp*.05*rng.random(v.shape))
        s,mm,dd,ww=[q(v) for v in best];s/=max(1,s.sum()/.99);mm/=max(1,mm.sum());ww=np.minimum(ww,1)
    elif u<.65: s,mm,dd,ww=tie()
    elif u<.92: s,mm,dd,ww=two()
    else:
        s=rng.random(N)**rng.choice([1,3]);s*=rng.choice([.3,.6,.95])/s.sum();mm=rng.random(C)**rng.choice([1,4]);mm/=mm.sum()
        dd=rng.random((N,C))*rng.choice([.1,1,3])*(rng.random((N,C))<rng.choice([.3,1]));ww=rng.random(N*(N+1)//2)**rng.choice([.2,1,4])
    o.set_initial(y,s);o.set_initial(M,mm);o.set_initial(D,dd);o.set_initial(W,ww)
    try: g=o.solve().value
    except Exception: continue
    v=float(g(obj))
    if not res or v<min(r[0] for r in res)-1e-7: best=[np.atleast_1d(g(y)),np.atleast_1d(g(M)),np.array(g(D)).reshape(N,C),np.atleast_1d(g(W))]
    res.append((v,float(g(x)),g(y),g(M),np.array(g(D)).reshape(N,C),np.array([[g(w(i,j)) for j in range(N)] for i in range(N)]),np.atleast_1d(g(O))))
res.sort(key=lambda t:t[0]);print(pat,'closed>=',fcl,'x',xl,xh,'H',H,'off',off,'starts',n,'solved',len(res),'min free_A/x^2',[round(r[0],4) for r in res[:6]])
if res:
    r=res[0];print(' x %.4f y'%r[1],r[2],'M',r[3],'open left',r[6]);print(' D',str(r[4]).replace('\n','\n   '));print(' W',str(r[5]).replace('\n','\n   '))
