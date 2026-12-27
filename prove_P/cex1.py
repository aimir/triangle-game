import sys
from model import *
eps=float(sys.argv[1]);c=float(sys.argv[2]);n=int(sys.argv[3]);pf=float(sys.argv[4]) if len(sys.argv)>4 else 1.
eta=c*eps;w=np.exp(-2*(1-eta)**2);p=pf*(2*eta*eps+(2-w)*eps**2)
t=1e-10;M=Model([1-2*p-2*t,p,p,t,t]);R,A,B,j,k=range(5)
L=(1-eta)/M.m[R]
for q in range(1):
    a=M.play(A,R,L,n);b=M.play(B,R,L,n)
print('stars',a/L,b/L,'x_s',M.x()[A],M.x()[B],'W_sR',M.W[A,R],'W_ss',M.W[A,A],M.W[A,B],'U_s',M.W[A]@M.m,'eta^2',eta**2)
a=M.play(j,A,eps/p,n);b=M.play(k,B,eps/p,n)
v=M.P(j,k);print('eps',eps,'done',a*p/eps,b*p/eps,'maxS',M.maxS,'W_jA',M.W[j,A],'W_jk',M.W[j,k])
print('P value-1: %.4e   /eps^2 %.4f   T %.5f x %.5f u %.6f'%(v[0]-1,(v[0]-1)/(v[1]*v[2]),v[1],v[2],v[3]))
