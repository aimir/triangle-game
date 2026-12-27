# as curve2 but rho,e piecewise linear on m cells, constraints on an s-times finer grid, margin dl
import numpy as np, sys, time
from scipy.optimize import linprog
m,s,X,dl,inp,out=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),sys.argv[5],sys.argv[6]
t0=time.time(); K=np.linspace(0,X,m+1); nf=m*s+1; M=np.linspace(0,X,nf); n=m+1
P=np.zeros((nf,n))
for i in range(nf):
    j=min(i//s,m-1); t=(i-j*s)/s; P[i,j]=1-t; P[i,j+1]=t
hh=X/(nf-1); Qf=np.zeros((nf,nf))
for i in range(1,nf): Qf[i]=Qf[i-1]; Qf[i,i-1]+=hh/2; Qf[i,i]+=hh/2
QP=Qf@P; I0=M*M/2
def model(rho,e):
    I=QP@e-I0; b=1/I[-1]; w=np.maximum(0,1-I*b); R=P@rho; r=w*R; N=np.exp(-b*(QP@rho)); return b,I,w,R,r,N,P@e
def cons(mo):
    b,I,w,R,r,N,E=mo; A=np.outer(E,N)+np.outer(N,r)-1+dl; B=np.outer(N,M+r); return A,B+B.T-1+dl
def merit(rho,e):
    mo=model(rho,e);A,B=cons(mo); return mo[0]+40*max(0,A.max())+40*max(0,B.max())
z=np.load(inp); f=X/z['M'][-1]; rho=np.interp(K,z['M']*f,z['rho']); e=np.interp(K,z['M']*f,z['e'])
tr=.02; cur=merit(rho,e); iu,ju=np.triu_indices(nf); Zf=np.zeros((nf,n))
for it in range(2000):
    if time.time()-t0>47 or tr<2e-6: break
    mo=model(rho,e); b,I,w,R,r,N,E=mo; A,B=cons(mo); qm=QP[-1]
    db=np.r_[np.zeros(n),-b*b*qm]; dw=np.hstack([Zf,-b*QP+b*b*np.outer(I,qm)])
    dr=R[:,None]*dw+w[:,None]*np.hstack([P,Zf]); dN=-N[:,None]*(np.hstack([b*QP,Zf])+np.outer(QP@rho,db)); de=np.hstack([Zf,P])
    marg=3*tr+.002; i,j=np.where(A>-marg); JA=N[j][:,None]*de[i]+E[i][:,None]*dN[j]+N[i][:,None]*dr[j]+r[j][:,None]*dN[i]
    sl=B[iu,ju]>-marg; k,l=iu[sl],ju[sl]; q=M+r
    JB=N[k][:,None]*dr[l]+q[l][:,None]*dN[k]+N[l][:,None]*dr[k]+q[k][:,None]*dN[l]
    J=np.vstack([JA,JB]); rhs=-np.r_[A[i,j],B[k,l]]
    if len(J)>4000:
        pick=np.argsort(rhs)[:4000]; J=J[pick]; rhs=rhs[pick]
    res=linprog(np.r_[db,40],A_ub=np.hstack([J,-np.ones((len(J),1))]),b_ub=rhs,bounds=[(max(-4*tr,-x),4*tr) for x in rho]+[(-tr,tr)]*n+[(0,None)],method='highs-ipm')
    if res.x is None: tr/=2; continue
    r2=np.maximum(0,rho+res.x[:n]); e2=e+res.x[n:2*n]; new=merit(r2,e2)
    if new<cur-1e-8: rho,e,cur=r2,e2,new; tr=min(1.5*tr,.05)
    else: tr/=2.5
mo=model(rho,e); A,B=cons(mo); b=mo[0]
print('m',m,'s',s,'X',X,'margin',dl,'it',it,'beta %.5f c %.5f viol %.1e %.1e tr %.1e'%(b,b**.5,A.max(),B.max(),tr),'min g',(mo[6]-M).min())
np.savez(out,M=K,rho=rho,e=e)
