# States: M (weighted level), nu<=N(M)=exp(-beta int rho), r=w*rho, w=1-beta int g, g=e-M, beta=1/int_0^X g.
# [A] N(b)e(a)+N(a)r(b)<=1   [B] N(a)(b+r(b))+N(b)(a+r(a))<=1   for all a,b in [0,X].  minimise beta.
import numpy as np, sys, time
from scipy.optimize import linprog
m=int(sys.argv[1]); X=float(sys.argv[2]); t0=time.time(); M=np.linspace(0,X,m+1); hh=X/m; n=m+1
Q=np.zeros((n,n))
for i in range(1,n): Q[i]=Q[i-1]; Q[i,i-1]+=hh/2; Q[i,i]+=hh/2
def model(rho,e):
    g=e-M; I=Q@g; b=1/I[-1]; w=np.maximum(0,1-I*b); r=w*rho; N=np.exp(-b*(Q@rho)); return b,I,w,r,N
def cons(rho,e):
    b,I,w,r,N=model(rho,e); A=np.outer(e,N)+np.outer(N,r)-1; q=M+r; B=np.outer(N,q); return A,B+B.T-1
def merit(rho,e):
    A,B=cons(rho,e); return model(rho,e)[0]+40*max(0,A.max())+40*max(0,B.max())
if len(sys.argv)>3:
    z=np.load(sys.argv[3]); rho=np.interp(M,z['M']*X/z['M'][-1],z['rho']); e=np.interp(M,z['M']*X/z['M'][-1],z['e'])
else:
    rho=np.full(n,.12)+.5*M; e=np.maximum(M,np.full(n,.86))
tr=.05; cur=merit(rho,e); iu,ju=np.triu_indices(n)
for it in range(1000):
    if time.time()-t0>48 or tr<1e-6: break
    b,I,w,r,N=model(rho,e); A,B=cons(rho,e); qm=Q[-1]
    db=np.r_[np.zeros(n),-b*b*qm]                       # wrt (rho,e)
    dw=np.hstack([np.zeros((n,n)),-b*Q+b*b*np.outer(I,qm)])
    dr=rho[:,None]*dw; dr[np.arange(n),np.arange(n)]+=w
    dN=-N[:,None]*(np.hstack([b*Q,np.zeros((n,n))])+np.outer(Q@rho,db))
    de=np.hstack([np.zeros((n,n)),np.eye(n)])
    marg=5*tr+.01; i,j=np.where(A>-marg); JA=N[j][:,None]*de[i]+e[i][:,None]*dN[j]+N[i][:,None]*dr[j]+r[j][:,None]*dN[i]
    s=B[iu,ju]>-marg; k,l=iu[s],ju[s]; q=M+r
    JB=N[k][:,None]*dr[l]+q[l][:,None]*dN[k]+N[l][:,None]*dr[k]+q[k][:,None]*dN[l]
    J=np.vstack([JA,JB]); rhs=-np.r_[A[i,j],B[k,l]]
    sc=np.r_[np.full(n,4.),np.ones(n)]
    res=linprog(np.r_[db,40],A_ub=np.hstack([J,-np.ones((len(J),1))]),b_ub=rhs,bounds=[(max(-4*tr,-x),4*tr) for x in rho]+[(-tr,tr)]*n+[(0,None)],method='highs-ipm')
    if res.x is None: tr/=2; continue
    r2=np.maximum(0,rho+res.x[:n]); e2=e+res.x[n:2*n]; new=merit(r2,e2)
    if new<cur-1e-8: rho,e,cur=r2,e2,new; tr=min(1.5*tr,.1)
    else: tr/=2.5
b,I,w,r,N=model(rho,e); A,B=cons(rho,e)
print('m',m,'X',X,'it',it,'beta %.5f c %.5f viol %.1e %.1e tr %.1e'%(b,b**.5,A.max(),B.max(),tr))
for i in range(0,n,max(1,m//12)): print('  M=%.3f N=%.4f r=%.4f e=%.4f w=%.4f'%(M[i],N[i],r[i],e[i],w[i]))
np.savez('c2_%d_%s.npz'%(m,sys.argv[2]),M=M,rho=rho,e=e)
