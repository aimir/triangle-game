import sys,time
from ptree import *
# types: 0 X, 1 Y, 2 tiny in X, 3 tiny in Y
def star(i,seq,n):
    nd=[]
    for t,l in reversed(seq): nd=[((i,),(t,),l,n,nd)]
    return nd[0]
def tree(x,cuts,ns,n,leaves):
    m=[x,1-x]
    def rec(k):
        ch=[star(i,[(t,l/m[t]) for t,l in sq],n) for i,sq in leaves(cuts[k])]
        if k+1<len(cuts): ch.append(rec(k+1))
        return ((0,2),(1,3),cuts[k]-(cuts[k-1] if k else 0),ns,ch)
    return [rec(0)]
b=float(sys.argv[1]);n=int(sys.argv[2])
fam={'one':lambda d:[(i,[(t,1.05)]) for i in(2,3) for t in (0,1)],
 'two':lambda d:[(i,[(t,l),(1-t,1.05)]) for i in(2,3) for t in (0,1) for l in (.2,)]}
for x in ([float(sys.argv[3])] if len(sys.argv)>3 else (.5,.3,.15,.05)):
  for nm in fam:
    t=time.time();T=Tree(b,[x,1-x,0.,0.],tree(x,[.2,.4,.6],3,n,fam[nm]));v=T.solve(50);print(b,'x',x,nm,'v %.4f bound %.4f'%v,'%.1fs'%(time.time()-t),len(T.P.lb),sum(T.P.it),flush=True)
