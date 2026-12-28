"""One set X (mass x) is raised on the rest B; at several moments Maker may switch to a tiny star taken out of X, out of B, on B first or on X first.
Compares Breaker's best answer with the guess 1 - sqrt(zeta^2 + x/2) (claims inside X serve two vertices of X, nothing else is gained)."""
import sys
from ptree import *
beta=float(sys.argv[1]);cuts=[.2,.35,.5,.65,.8];z2=max(0.,1-2/beta)
def star(i,seq,n):
    nd=[]
    for t,l in reversed(seq): nd=[((i,),(t,),l,n,nd)]
    return nd[0]
for x in (.05,.1,.2,.3,.5):
    m=[x,1-x,0,0];b=1-x;row=[]
    for n in (12,24):
        def rec(k):
            q=cuts[k]-(cuts[k-1] if k else 0)
            ch=[star(2,[(1,(1.02-cuts[k])/b)],n),star(3,[(1,1.02/b)],n),star(3,[(0,.6*x/x),(1,1.02/b)],n),star(2,[(0,.6),(1,(1.02-cuts[k])/b)],n)]
            if k+1<len(cuts): ch.append(rec(k+1))
            return ((0,2),(1,3),q/b,max(2,n//6),ch)
        v,bd=Tree(beta,m,[rec(0)]).solve(35,3e-3);row.append('%.4f(%.4f)'%(v,bd))
    print('beta',beta,'x',x,'value(bound) at two step sizes',*row,'guess %.4f'%(1-np.sqrt(z2+x/2)),'one star of mass x alone %.4f'%Tree(beta,m[:2],[((0,),(1,),1.05/b,40,[])]).solve(10)[0],flush=True)
