"""Independent check of (V_beta) (second agent; not based on vert_exact.py): evaluates (V1), (V2) of labels.tex straight from their
statement for the table, on a grid of 1601 x 1601 points and at 4 million random points. Floating point, so a cross-check, not a proof:
the proof is the exact check in vert_exact.py. usage: vert_indep.py vert_table.txt beta"""
import sys,numpy as np
from fractions import Fraction as F
t=open(sys.argv[1]).read().split();n=int(t[0]);X=float(t[1]);Q=int(t[2]);r=np.array(t[3:],float).reshape(-1,2)/Q;be=float(sys.argv[2])
nodes=np.linspace(0,X,n+1);h=X/n
cv=np.concatenate([[0],np.cumsum((r[:-1,0]+r[1:,0])/2*h)]);cE=np.concatenate([[0],np.cumsum((r[:-1,1]+r[1:,1])/2*h)])
def ev(M):
    k=np.minimum((M/h).astype(int),n-1);s=M-nodes[k];v=r[k,0]+(r[k+1,0]-r[k,0])*s/h;e=r[k,1]+(r[k+1,1]-r[k,1])*s/h
    N=1-(cv[k]+(r[k,0]+v)/2*s);G=cE[-1]-(cE[k]+(r[k,1]+e)/2*s);return N,v,G,e
W0=be*ev(np.array([0.]))[2][0]
def slack(M,Mp):
    N,v,G,e=ev(M);Np,vp,Gp,ep=ev(Mp);c=be/W0      # W = beta G / W0, so W(0)=1
    q,qp=v/N*G*c,vp/Np*Gp*c;E,Ep=e*c,ep*c;T=Np*M+N*Mp
    return be-(Np*q+N*qp+be*T),be-(Np*E+N*qp+be*T)
g=np.linspace(0,X,1601);A,B=np.meshgrid(g,g);a,b=slack(A.ravel(),B.ravel())
rng=np.random.default_rng(5);R=rng.random((4000000,2))*X;c,d=slack(R[:,0],R[:,1])
print('W(0) before scaling %.6f (>=1 needed), N(X) %.5f, min E %.4f'%(W0,ev(np.array([X-1e-12]))[0][0],r[:,1].min()))
print('beta %.3f: least slack V1 %.2e / %.2e, V2 %.2e / %.2e (grid / random)'%(be,a.min(),c.min(),b.min(),d.min()))
