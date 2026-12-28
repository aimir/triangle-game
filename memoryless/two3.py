"""Memoryless target F*(D) for two types in model P0 (no credit for forced claims).
Unknown: F_e(D), e in {AA,AB,BB}, on a grid of densities D.  Linear conditions, for each play e at each reachable D with F_e(D)>0:
  V(D)-V(D+h e) <= beta*(1-S_e)*w_e*h,   V = sum w_e F_e,  w=(a^2/2, ab, b^2/2),
  S_e = mean of the threats at both ends of the step (second order; NUMERICAL, not a guarantee).
F_e(0)=1, 0<=F<=1, F nonincreasing in every density.  Closed pairs: iterate (violated conditions -> force F_e=0 there, drop the condition)."""
import sys,itertools,numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
a=float(sys.argv[1]);beta=float(sys.argv[2]);N=int(sys.argv[3]);X=float(sys.argv[4]) if len(sys.argv)>4 else 1.05
b=1-a;w=np.array([a*a/2,a*b,b*b/2])
# range of each density: level about X from this pair alone
top=np.array([min(X/a,6.),X/max(a,b) if False else X/b,X/b]);top[1]=X/b if a<=b else X/a
import os
if os.environ.get('TOP0'): top[0]=float(os.environ['TOP0'])   # range of d_AA; at the end of the range the pair must be closed
h=top/N;sh=(N+1,)*3
idx=lambda D,e:3*(D[0]*sh[1]*sh[2]+D[1]*sh[2]+D[2])+e
nodes=list(itertools.product(range(N+1),repeat=3));nv=3*len(nodes)
def Scoef(d,e):   # coefficients of S_e in (F_AA,F_AB,F_BB)
    if e==0: return (2*a*d[0],2*b*d[1],0.)
    if e==2: return (0.,2*a*d[1],2*b*d[2])
    return (a*d[1],a*d[0]+b*d[2],b*d[1])   # T_A(B)=a dAA F_AB+b dAB F_BB ; T_B(A)=a dAB F_AA+b dBB F_AB
def solve(closed,reach):
    R=[];C=[];V=[];rhs=[];n=0;tags=[]
    for D in nodes:
        for e in range(3):
            if D[e]==N: continue
            E=list(D);E[e]+=1;E=tuple(E)
            for f in range(3):
                R+=[n,n];C+=[idx(E,f),idx(D,f)];V+=[1.,-1.];
                rhs.append(0.);n+=1
            if (D not in reach) or closed[idx(D,e)]: continue
            c0=Scoef(np.array(D)*h,e);c=Scoef(np.array(E)*h,e);k=beta*w[e]*h[e];s=1/w[e]
            for f in range(3):
                R+=[n,n];C+=[idx(D,f),idx(E,f)];V+=[(w[f]+.5*k*c0[f])*s,(-w[f]+.5*k*c[f])*s]
            R.append(n);C.append(nv+len(tags));V.append(-1.);rhs.append(k*s);tags.append((D,e));n+=1
    m=len(tags);A=coo_matrix((V,(R,C)),shape=(n,nv+m)).tocsr()
    ub=np.ones(nv+m);ub[:nv][closed]=0;ub[nv:]=1e3;lb=np.zeros(nv+m)
    for e in range(3): lb[idx((0,0,0),e)]=1.
    cost=np.concatenate([np.full(nv,1e-7),np.ones(m)])
    r=linprog(cost,A_ub=A,b_ub=rhs,bounds=np.c_[lb,ub],method='highs-ipm')
    return r,tags
def reachable(closed):
    R=set([(0,0,0)])
    for D in nodes:
        for e in range(3):
            if D[e]>0:
                P=list(D);P[e]-=1;P=tuple(P)
                if P in R and not closed[idx(P,e)]: R.add(D);break
    return R
if __name__=='__main__':
    closed=np.zeros(nv,bool);reach=set(nodes)
    for it in range(25):
        r,tags=solve(closed,reach)
        if r.x is None: print('solver:',r.message[:80]);break
        F=r.x[:nv];sl=r.x[nv:];bad=[t for t,s in zip(tags,sl) if s>1e-5]
        print('it %d: total violation %.5f, violated %d, conditions %d, reachable %d'%(it,sl.sum(),len(bad),len(tags),len(reach)),flush=True)
        if not bad: break
        mxs=sl.max();bad=[t for t,q in zip(tags,sl) if q>.5*mxs]
        for D,e in bad:                      # close the pair there and at all larger densities
            for G in itertools.product(range(D[0],N+1),range(D[1],N+1),range(D[2],N+1)): closed[idx(G,e)]=True
        if any(closed[idx((0,0,0),e)] for e in range(3)): print('would have to be closed at the start: no');break
        reach=reachable(closed)
    np.savez('two_%g_%g_%d.npz'%(a,beta,N),F=F,closed=closed,h=h,N=N,a=a)
