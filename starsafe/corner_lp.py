# Corner position of Theorem 1, model P. LP over ALL Breaker answers: the play K x Q of level s*eps (small steps), then the star of a clone of K (plays Q, may switch to W1 at any grid time)
# or the star of a clone of Q (plays K, may switch to W2 at any grid time). Breaker's claims in the play may go to every open pair, claims in a star to every open pair of its centre.
# Printed: smallest possible (largest S - 1)/eps over all answers. Positive = no answer keeps the position star-safe.
import sys,numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
def run(beta,eps,mu,theta,s,n,ml=1/16.,mn=1/16.,w1=None,w2=None,verbose=0):
    x=y=1-eps; w=theta*beta*eps*eps; w1=w if w1 is None else w1; w2=w if w2 is None else w2
    a=s*eps; h=a/n
    P=['KQ','K1','K2','Q1','Q2','LQ','L1','NQ'];ix={p:i for i,p in enumerate(P)}
    def cost(p,t): # divided by mu^2
        r=1-beta*t*x/ml if p=='LQ' else 1.
        return {'KQ':mu*mu,'K1':mu*w1,'K2':mu*w2,'Q1':mu*w1,'Q2':mu*w2,'LQ':ml*mu*r,'L1':ml*w1,'NQ':mn*mu}[p]/mu**2
    # star steps
    T=1.2*eps; m=max(4,int(round(T/h))); 
    nv=0
    def new(k):
        nonlocal nv; r=np.arange(nv,nv+k); nv+=k; return r
    F=[new(8) for _ in range(n+1)]          # shares after step i
    # star K': phi_Q,phi_1,phi_2 ; star Q': phi_K,phi_1,phi_2,phi_L,phi_N
    PK=[new(3) for _ in range(m+1)]; PQ=[new(5) for _ in range(m+1)]
    z=new(1)[0]
    A=[];b=[];Ae=[];be=[]
    def le(row,rhs): A.append(row); b.append(rhs)
    def eq(row,rhs): Ae.append(row); be.append(rhs)
    for p in range(8): eq({F[0][p]:1.},1.)
    U=beta/mu  # budget per unit of level, divided by mu^2:  beta*mu^2*dd/mu^2, dd=h/mu
    for i in range(n):
        row={}
        for p in range(8):
            c=cost(P[p],i*h); row[F[i][p]]=row.get(F[i][p],0)+c; row[F[i+1][p]]=-c
            le({F[i+1][p]:1.,F[i][p]:-1.},0.)
        # sum c (F_i-F_{i+1}) <= beta(1-x F_LQ) h/mu
        row[F[i][ix['LQ']]]=row.get(F[i][ix['LQ']],0)+U*h*x
        sc=1/(U*h*eps); le({k:v*sc for k,v in row.items()},U*h*sc)
    E=F[n]
    for q,p in enumerate(['KQ','K1','K2']): eq({PK[0][q]:1.,E[ix[p]]:-1.},0.)
    for q,p in enumerate(['KQ','Q1','Q2','LQ','NQ']): eq({PQ[0][q]:1.,E[ix[p]]:-1.},0.)
    ck=[mu,w1,w2]
    for j in range(m):
        row={}
        for q in range(3):
            row[PK[j][q]]=ck[q]; row[PK[j+1][q]]=-ck[q]; le({PK[j+1][q]:1.,PK[j][q]:-1.},0.)
        row[E[ix['LQ']]]=beta*h*x; sc=1/(beta*h*eps); le({k:v*sc for k,v in row.items()},beta*h*sc)
        t=a+j*h; cq=[mu,w1,w2,ml*max(0,1-beta*t*x/ml),mn]
        row={}
        for q in range(5):
            row[PQ[j][q]]=cq[q]; row[PQ[j+1][q]]=-cq[q]; le({PQ[j+1][q]:1.,PQ[j][q]:-1.},0.)
        row[PQ[j][3]]+=beta*h*x; le({k:v*sc for k,v in row.items()},beta*h*sc)
    base=(list(A),list(b))
    c=np.zeros(nv); c[z]=1
    def solve(jk,ok,jq,oq):
        A2=list(base[0]);b2=list(base[1])
        # before index jk: S_{K'1}<=1+eps z ; from jk on phi (W1 or Q) = 0
        for j in range(min(jk,m)+1):
            if j<jk: A2.append({E[ix['L1']]:x/eps,E[ix['Q1']]:(a+j*h)/eps,z:-1.});b2.append(1/eps)
        for j in range(min(jq,m)+1):
            if j<jq: A2.append({PQ[j][4]:y/eps,E[ix['K2']]:(a+j*h)/eps,z:-1.});b2.append(1/eps)
        ub=np.ones(nv);lb=np.zeros(nv);lb[z]=-5;ub[z]=50
        if jk<=m: ub[PK[jk][ok]]=0
        if jq<=m: ub[PQ[jq][oq]]=0
        def mat(R):
            M=lil_matrix((len(R),nv))
            for i,r in enumerate(R):
                for k,v in r.items(): M[i,k]=v
            return M.tocsr()
        r=linprog(c,A_ub=mat(A2),b_ub=b2,A_eq=mat(Ae),b_eq=be,bounds=np.c_[lb,ub],method='highs')
        return r.fun if r.status==0 else np.inf
    best=(np.inf,)
    st=max(1,m//12); J=list(range(0,m+1,st))+[m+1]
    # each star separately needs an index; the optimum is searched on a grid, then refined
    def scan(Jk,Jq,best):
        for jk in Jk:
            for jq in Jq:
                for ok in (1,0):
                    for oq in (2,0):
                        v=solve(jk,ok,jq,oq)
                        if v<best[0]-1e-9: best=(v,jk,ok,jq,oq)
        return best
    if verbose=='sym':
        for jk in J:
            v=solve(jk,1,jk,2)
            if v<best[0]: best=(v,jk,1,jk,2)
        return best,m
    best=scan(J,J,best)
    return best,m
if __name__=='__main__':
    beta=float(sys.argv[1]);eps=float(sys.argv[2]);mu=float(sys.argv[3]);theta=float(sys.argv[4]);s=float(sys.argv[5]);n=int(sys.argv[6])
    print(beta,eps,mu,theta,s,n,run(beta,eps,mu,theta,s,n,verbose=(sys.argv[7] if len(sys.argv)>7 else 0)))
