"""Maker plays INSIDE one set X of mass x (every edge serves two vertices of X); after every step he may launch a tiny star from X or from the rest B.
usage: clique.py beta x k     star level steps .05/k, trunk level steps x/(5k) (X x X can be closed near level x/beta)"""
from live import *
be=float(sys.argv[1]);x=float(sys.argv[2]);k=int(sys.argv[3]);b=1-x;m=[x,b,0.,0.];n=20*k      # types: X, B, tiny in X, tiny in B
def att(i): return [((2,),(1,),1.05/b,n,[]),((3,),(1,),1.05/b,n,[]),((2,),(0,),.5*b,n//2,[((2,),(1,),1.05/b,n,[])]),((3,),(0,),.5,n//2,[((3,),(1,),1.05/b,n,[])])]
v,lo,j,ok=solve(be,m,(0,2),(0,2),x/5/k,8*k,att,js=[k*i for i in range(1,9)],tl=10)
print('beta %g x %.2f k %d: value %.4f, lower bound %.4f, closed at step %s (level %.3f), all programs solved: %s   tiny star %.4f'%(be,x,k,v,lo,j,(j or 0)*x/5/k,ok,1-np.sqrt(max(0,1-2/be))),flush=True)
