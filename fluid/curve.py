# nu<=N(M)=exp(-int 2r/(1-M)^2).  [A] r<=1-N+hN   [B] N(a)(b+r(b))+N(b)(a+r(a))<=1 for all a,b in [0,1).  beta=2/(1-2h)
import numpy as np, sys, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
m=int(sys.argv[1]); top=0.995; t0=time.time()
M=np.linspace(0,top,m+1); 
# r piecewise constant on cells i=[M_i,M_{i+1}]; N at nodes; constraints checked with N at left node (upper bound on cell), M at right node
dw=2*(1/(1-M[1:])-1/(1-M[:-1]))   # int 2/(1-M)^2 over the cell
L=np.tril(np.ones((m,m)),-1)*dw    # G at left node = L r
def viol(r,h):
    N=np.exp(-L@r); q=M[1:]+r; B=np.outer(N,q); return N,q,(B+B.T-1).max(),(r-(1-N+h*N)).max()
r=np.full(m,0.0); h=.2
# start: feasible-ish from saturated A with cap
acc=0
for i in range(m):
    N=np.exp(-acc); r[i]=min(.8*(1-N+h*N),.45*(1-M[i+1])); acc+=dw[i]*r[i]
tr=.03; iu,ju=np.triu_indices(m)
def merit(r,h): N,q,b,a=viol(r,h); return h+20*max(0,b)+20*max(0,a)
cur=merit(r,h)
for it in range(400):
    if time.time()-t0>50: break
    N,q,b,a=viol(r,h); dN=-(N[:,None]*L)
    V=np.outer(N,q);V=V+V.T-1; sel=V[iu,ju]>-6*tr-.02; I,J=iu[sel],ju[sel]
    A=dN[I]*q[J][:,None]+dN[J]*q[I][:,None]; k=np.arange(len(I)); A[k,J]+=N[I]; A[k,I]+=N[J]
    bB=-V[I,J]; A1=np.eye(m)+dN*(1-h); bA=(1-N+h*N)-r
    Aub=np.vstack([np.hstack([A,np.zeros((len(I),1)),-np.ones((len(I),1))]),np.hstack([A1,-N[:,None],-np.ones((m,1))])])
    res=linprog(np.r_[np.zeros(m),1,20],A_ub=Aub,b_ub=np.r_[bB,bA],bounds=[(max(-tr,-x),tr) for x in r]+[(-min(tr,h),tr),(0,None)],method='highs')
    if res.status!=0: tr/=2; continue
    r2=np.maximum(0,r+res.x[:m]);h2=h+res.x[m]; new=merit(r2,h2)
    if new<cur-1e-9: r,h,cur=r2,h2,new; tr=min(tr*1.5,.1)
    else: tr/=2
    if tr<1e-7: break
N,q,b,a=viol(r,h); beta=2/(1-2*h)
print('m',m,'it',it,'h %.5f'%h,'violB %.1e violA %.1e'%(b,a),'beta %.5f c %.5f'%(beta,beta**.5))
for i in range(0,m,max(1,m//14)): print('  M=%.3f N=%.4f r=%.4f cap=%.4f'%(M[i],N[i],r[i],1-N[i]+h*N[i]))
np.savez('curve%d.npz'%m,M=M,r=r,h=h)
