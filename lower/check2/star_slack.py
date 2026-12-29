# How large must the slack Gamma be if Breaker starts with A0 closed pairs outside P? Lemma "star" says 4000+60 sqrt(A0).
# (For the older star lemma the right order was A^(2/3), with complete bipartite graphs. The new rule also looks at the degree.)
# d0=0. Breaker puts all free claims at x and keeps the vertices with large waste+degree for the end; Maker takes the worst allowed vertex.
import numpy as np, sys, time
from math import sqrt
def win(q,edges,slack):
    n=(q*q+3*q)//2+3+int(slack); C=np.zeros((n,n),bool)
    for (a,b,c,d) in edges:
        if max(b,d)>=n: return None
        C[a:b,c:d]=True; C[c:d,a:b]=True
    np.fill_diagonal(C,False)
    R=np.ones(n,bool); R[0]=False; waste=np.zeros(n,np.int64); deg=C.sum(1).astype(np.int64); d=0
    while True:
        idx=np.flatnonzero(R)
        if len(idx)==0: return False
        w=waste[idx]; f=deg[idx]; good=idx[(w<=3*w.mean())&(f<=3*f.mean())]
        s=waste[good]*10**6+deg[good]; y=good[np.argmax(s)]
        R[y]=False; deg-=C[y]; free=q-(d-waste[y]); 
        if free<0: return True
        C[y,:]|=False; waste+=C[y]; d+=1               # forced answers lie inside N, they never matter again
        ridx=np.flatnonzero(R); o=ridx[np.argsort(waste[ridx]*10**6+deg[ridx],kind="stable")][:free]
        R[o]=False; deg-=C[o].sum(0)
def need(q,edges):
    lo,hi=-1,8
    while not win(q,edges,hi): lo,hi=hi,hi*2
    while hi-lo>max(1,hi//50):
        m=(lo+hi)//2
        if win(q,edges,m): hi=m
        else: lo=m
    return hi
q=int(sys.argv[1]); t=time.time()
for A in [int(x) for x in sys.argv[2].split(",")]:
    out=[]; best=0
    for name,s in [("clique",None)]+[("K(s,t) s=%g*A^(1/3)"%c,c*A**(1/3)) for c in (.35,.7,1.4,4)]+[("K(s,s)",sqrt(A))]:
        if s is None: m=int(sqrt(2*A))+1; e=[(1,1+m,1,1+m)]
        else: s=max(1,int(s)); e=[(1,1+s,1+s,1+s+A//s)]
        if e[0][3]>(q*q)//2: out.append(name+": too big"); continue
        r=need(q,e); best=max(best,r); out.append("%s: %d"%(name,r))
    print("q=%d A0=%d: slack needed  %s | best/sqrt(A0)=%.2f best/A0^(2/3)=%.3f (%.0f s)"%(q,A,", ".join(out),best/sqrt(A),best/A**(2/3),time.time()-t),flush=True)
