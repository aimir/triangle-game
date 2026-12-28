# Independent check of the position P of starsafe.tex (all of K,Q,W1,W2 at level x), generic code: LP over all claims at all open pairs in the play K x Q, then the star of K' (plays Q, then W1) and of Q' (plays K, then W2).
import sys,numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
K,Q,W1,W2,L,M,N1,N2=range(8)
def setup(beta,eta,eps,theta,mu=None):
    nu=eta+eps; mu=np.sqrt(nu)*eps if mu is None else mu; w=theta*beta*nu*eps; x=(1-nu)/2; m0=1/32.
    m=np.array([mu,mu,w,w,m0,m0,m0,m0]); d=np.zeros((8,8)); O=np.zeros((8,8),bool)
    for a,b in ((K,L),(Q,M),(W1,N1),(W2,N2)): d[a,b]=d[b,a]=x/m0
    for a,b in ((K,Q),(K,W1),(K,W2),(Q,W1),(Q,W2),(K,M),(K,N1),(Q,L),(Q,N2),(L,W1),(M,W2)): O[a,b]=O[b,a]=1
    return m,d,O,nu,mu,w,x
def lp(beta,eta,eps,theta,s,n,mu=None,model='P'):
    m,d0,O,nu,mu,w,x=setup(beta,eta,eps,theta,mu)
    prs=[(a,b) for a in range(8) for b in range(a+1,8) if O[a,b]]; ip={}
    for q,(a,b) in enumerate(prs): ip[a,b]=ip[b,a]=q
    h=s*eps/n; m2=int(np.ceil(1.8*eps/h)); nv=0; R=[];rh=[];Re=[];re=[]
    def var(k):
        nonlocal nv; v=np.arange(nv,nv+k); nv+=k; return v
    F=[var(len(prs)) for _ in range(n+1)]; z=var(1)[0]
    d=d0.copy(); rho=lambda d,a,b: 1. if model=='P0' else max(0,1-beta*np.dot(m*d[a],d[:,b]))
    def add(row,q,c): row[q]=row.get(q,0)+c
    for v in F[0]: Re.append({v:1.}); re.append(1.)
    for i in range(n):
        dd=h/mu; row={}
        for q,(a,b) in enumerate(prs):
            c=m[a]*m[b]*rho(d,a,b); add(row,F[i][q],c); add(row,F[i+1][q],-c); R.append({F[i+1][q]:1.,F[i][q]:-1.}); rh.append(0.)
        B=beta*mu*mu*dd
        for k in range(8):   # S_KQ
            if (k,Q) in ip: add(row,F[i][ip[k,Q]],B*m[k]*d[K,k])
            if (k,K) in ip: add(row,F[i][ip[k,K]],B*m[k]*d[Q,k])
        sc=1/(B*nu); R.append({k:v*sc for k,v in row.items()}); rh.append(B*sc)
        d[K,Q]+=dd; d[Q,K]+=dd
    E=F[n]; stars=[]
    for u,p,t in ((K,Q,W1),(Q,K,W2)):
        op=[k for k in range(8) if O[u,k]]; ph=[var(len(op)) for _ in range(m2+1)]; io={k:j for j,k in enumerate(op)}
        for k in op: Re.append({ph[0][io[k]]:1.,E[ip[u,k]]:-1.}); re.append(0.)
        X=m*d[u]; con=[]
        def Srow(k,j,X):  # S_{u'k} as a row, with phi at step j
            r={}
            for l in range(8):
                if (l,k) in ip and X[l]>0: add(r,E[ip[l,k]],X[l])
                if l in io and d[k,l]>0: add(r,ph[j][io[l]],m[l]*d[k,l])
            return r
        for j in range(m2+1):
            con.append(Srow(t,j,X))
            if j==m2: break
            row={kk:v*beta*h for kk,v in Srow(p,j,X).items()}
            for k in op:
                rr=1. if model=='P0' else max(0,1-beta*np.dot(X,d[:,k])); c=m[k]*rr
                add(row,ph[j][io[k]],c); add(row,ph[j+1][io[k]],-c); R.append({ph[j+1][io[k]]:1.,ph[j][io[k]]:-1.}); rh.append(0.)
            sc=1/(beta*h*nu); R.append({k:v*sc for k,v in row.items()}); rh.append(beta*h*sc); X=X.copy(); X[p]+=h
        stars.append((con,ph,io[t],io[p]))
    def mat(R):
        i=[];j=[];v=[]
        for a,r in enumerate(R):
            for k,c in r.items(): i.append(a);j.append(k);v.append(c)
        return coo_matrix((v,(i,j)),shape=(len(R),nv)).tocsr()
    c=np.zeros(nv); c[z]=1; Ae=mat(Re)
    def solve(j1,o1,j2,o2):
        R2=list(R);r2=list(rh);ub=np.ones(nv);lb=np.zeros(nv);lb[z]=-5;ub[z]=99
        for (con,ph,it,ip_),j0,o in ((stars[0],j1,o1),(stars[1],j2,o2)):
            for j in range(min(j0,m2+1)):
                r={k:v/eps for k,v in con[j].items()}; r[z]=-1.; R2.append(r); r2.append((1-eta)/eps)
            if j0<=m2: ub[ph[j0][it if o==0 else ip_]]=0
        r=linprog(c,A_ub=mat(R2),b_ub=r2,A_eq=Ae,b_eq=re,bounds=np.c_[lb,ub],method='highs'); return r.fun if r.status==0 else np.inf
    J=sorted(set(list(range(0,m2+1,max(1,m2//10)))+[m2+1])); best=(np.inf,)
    for j1 in J:
        for j2 in J:
            if j2<j1: continue
            for o in ((0,0),(0,1),(1,0),(1,1)):
                v=solve(j1,o[0],j2,o[1])
                if v<best[0]: best=(v,j1,j2,o)
    return best,m2
if __name__=='__main__':
    a=sys.argv; r=lp(float(a[1]),float(a[2]),float(a[3]),float(a[4]),float(a[5]),int(a[6]),model=a[7] if len(a)>7 else 'P')
    print(' '.join(a[1:]),'excess/eps',round(r[0][0],4),r)
