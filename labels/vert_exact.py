"""Exact check (integers only) of the vertex criterion (V_beta) of labels.tex for the table vert_table.txt.
Table: n, X, Q, then for k=0..n the integers V_k, E_k. N(M)=1-int_0^M v, v linear between the nodes X k/n with values V_k/Q;
G=W/beta: G(X)=0, -G' linear between the nodes with values E_k/Q. p=v/N, q/beta=pG.
Checked on every pair of cells (k,l), with upper bounds of all terms:   (all divided by beta)
  T + N_l q_k + N_k q_l <= 1,   T + N_l E_k + N_k q_l <= 1,   T = N_l M_{k+1} + N_k M_{l+1};   E > 0, N(X) > 0, beta G(0) >= 1.
usage: vert_exact.py vert_table.txt beta        (beta as a decimal; scale factor for a negative test: third argument)"""
import sys,numpy as np
from fractions import Fraction as F
L=open(sys.argv[1]).read().split();n=int(L[0]);X=F(L[1]);Q=int(L[2]);V=[int(x) for x in L[3::2]];E=[int(x) for x in L[4::2]];be=F(sys.argv[2])
if len(sys.argv)>3: E=[int(e*float(sys.argv[3])) for e in E]
assert len(V)==len(E)==n+1 and min(V)>=0
d=X/n;a,b=d.numerator,d.denominator;D=2*Q*b          # common denominator of N, G, M
N=[D]
for k in range(n): N.append(N[-1]-(V[k]+V[k+1])*a)
G=[0]
for k in reversed(range(n)): G.append(G[-1]+(E[k]+E[k+1])*a)
G=G[::-1];M=[2*Q*a*k for k in range(n+1)];o=lambda x:np.array(x,dtype=object)
ok=min(E)>0 and N[-1]>0 and be*F(G[0],D)>=1
q=o([-((-max(V[k],V[k+1])*G[k]*D)//(Q*N[k+1])) for k in range(n)]);Ec=o([2*b*max(E[k],E[k+1]) for k in range(n)]);Nc,Mc=o(N[:-1]),o(M[1:])
T=np.multiply.outer(Mc,Nc)+np.multiply.outer(Nc,Mc);A=T+np.multiply.outer(q,Nc)+np.multiply.outer(Nc,q);B=T+np.multiply.outer(Ec,Nc)+np.multiply.outer(Nc,q)
sa,sb=D*D-A.max(),D*D-B.max();ok=ok and sa>=0 and sb>=0
print('n',n,'X',float(X),'N(X) %.5f'%(N[-1]/D),'1/G(0) = %.6f'%(D/G[0]),'min E %.4f'%(min(E)/Q),'least slacks %.2e %.2e'%(sa/(D*D),sb/(D*D)),'beta',sys.argv[2],'CERTIFIED' if ok else 'fails')
