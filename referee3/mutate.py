# writes weakened copies of table.txt (last row kept, so that G(X,.)<=0 stays true); decimals, exact
import sys
from decimal import Decimal as D
src,out=sys.argv[1:3];tok=open(src).read().split();I,J=int(tok[0]),int(tok[1]);t=tok[2:];a=t[:I+1];z=t[I+1:I+J+2];p=[D(x) for x in t[I+J+2:2*I+J+3]];L=[D(x) for x in t[2*I+J+3:]];L=[L[i*(J+1):(i+1)*(J+1)] for i in range(I+1)]
def w(name,p,L):
    L=[[max(L[i][k] for k in range(j+1)) for j in range(J+1)] for i in range(I+1)]
    open(out+'/'+name,'w').write('\n'.join([f'{I} {J}',' '.join(a),' '.join(z),' '.join(f'{x:.9f}' for x in p)]+[' '.join(f'{x:.10f}' for x in r) for r in L])+'\n')
w('same',p,L)
for f in ('0.97','0.99','0.995','0.998'):w('lam'+f,p,[[x*D(f) for x in r] for r in L[:-1]]+[L[-1]])
w('one_entry',p,[L[0][:-1]+[L[0][-1]-D('0.0004')]]+L[1:])
for f in ('0.9','0.97','1.03','1.1'):w('p'+f,[x*D(f) for x in p],L)
M=[r[:] for r in L];M[15][J]-=D('0.0006');w('interior_entry',p,M)
