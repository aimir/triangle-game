"""Model P against a FIXED finite tree of Maker plays: Breaker's best placement of the free claims, by mixed integer LP.
State: d (Maker density, given by the tree), F (share surviving the free claims, the unknown).  W_ab = F_ab*rho_ab, rho_ab = max(0, 1 - beta*sum_k m_k d_ak d_kb).
Threats S_ab = sum_k m_k (d_ak F_kb + d_bk F_ka) over open pairs, linear in F.  Free claims beta(1-S) m_a m_b dd per step, cost of lowering F_xy by u: m_x m_y rho_xy u (half inside a group).
A node is (A, B, amount of d, steps, [children]); A and B are sets of types (tuples).  Every root-to-leaf path is one Maker schedule; Breaker does not know the branch in advance.
A play whose pair is closed (F=0) is void, and so is everything after it on that path (Maker's other options are then other branches of the tree).
Value: the smallest smax such that Breaker keeps S <= smax at all plays.  smax < 1: Breaker survives this tree.
"""
import numpy as np, scipy.sparse as sp, sys, time
from scipy.optimize import milp, LinearConstraint, Bounds
BIG=4.0
class Prob:
    def __init__(s): s.n=0; s.lb=[]; s.ub=[]; s.int=[]; s.r=[]; s.c=[]; s.v=[]; s.rub=[]; s.nr=0; s.obj={}
    def var(s,lb,ub,i=0): s.lb.append(lb); s.ub.append(ub); s.int.append(i); s.n+=1; return s.n-1
    def le(s,terms,b):
        for j,v in terms.items(): s.r.append(s.nr); s.c.append(j); s.v.append(v)
        s.rub.append(b); s.nr+=1
def solve(beta,m,tree,openchk=(),tl=100,gap=1e-3,verbose=False,ret=False,fixed=None):
    """openchk: extra pairs (a,b) that must have S<=smax or F=0 at the end of every edge"""
    m=np.array(m,float); K=len(m); P=Prob(); smax=P.var(0,3); P.obj[smax]=1.; rec=[]
    def add(D,j,v): D[j]=D.get(j,0)+v
    def rho(d): return np.maximum(0,1-beta*(d*m)@d)
    def Sterm(d,r,g,F,a,b,D,c):   # adds c*S_ab to the linear form D ; returns constant part
        for k in range(K):
            if r[k,b]>0 and d[a,k]>0: add(D,F[key(g,k,b)],c*m[k]*d[a,k])
            if r[k,a]>0 and d[b,k]>0: add(D,F[key(g,k,a)],c*m[k]*d[b,k])
    def key(g,a,b): return (min(g[a],g[b]),max(g[a],g[b]))
    def walk(nodes,d,g,F,zp,path):
        for idx,nd in enumerate(nodes):
            A,B,amt,ns,ch=nd; G={}; ng=[]
            for a in range(K):
                k=(g[a],a in A,a in B); G.setdefault(k,len(G)); ng.append(G[k])
            par={}
            for a in range(K): par[ng[a]]=g[a]
            mg=np.zeros(len(G)); 
            for a in range(K): mg[ng[a]]+=m[a]
            rep=[ng.index(x) for x in range(len(G))]
            Fp={(x,y):F[(min(par[x],par[y]),max(par[x],par[y]))] for x in range(len(G)) for y in range(x,len(G))}
            dc=d.copy(); dd=amt/ns; z=zp; a0,b0=A[0],B[0]; pr=sorted({(a,b) for a in A for b in B}); pk=(path+(idx,))
            tot=sum(m[a]*m[b]*(0.5 if a in B and b in A else 1) for a,b in pr)
            for t in range(ns):
                inc=np.zeros((K,K))
                for a in A:
                    for b in B: inc[a,b]=inc[b,a]=dd
                dm=dc+inc/2; de=dc+inc; r0=rho(dc); rm=rho(dm)
                # win condition at the played pairs, start of step
                for (a,b) in {(ng[a],ng[b]):(a,b) for a,b in pr}.values():
                    if r0[a,b]<=0: continue
                    D={smax:-1.}; Sterm(dc,r0,ng,Fp,a,b,D,1.); 
                    if z is not None: add(D,z,-BIG)
                    P.le(D,0.)
                # budget
                Fn={kk:P.var(0,1) for kk in Fp}; D={}; 
                for (x,y),v in Fp.items():
                    c=mg[x]*mg[y]*(.5 if x==y else 1)*rm[rep[x],rep[y]]/tot/dd if not (x==y) else mg[x]**2*.5*rm[rep[x],rep[x]]/tot/dd
                    add(D,v,c); add(D,Fn[(x,y)],-c); P.le({Fn[(x,y)]:1.,v:-1.},0.)
                for a,b in pr:
                    Sterm(dm,rm,ng,Fp,a,b,D,beta*m[a]*m[b]*(0.5 if a in B and b in A else 1)/tot)
                if z is not None: add(D,z,-1.5/dd)
                P.le(D,beta)
                zn=P.var(0,1,1)
                P.le({Fn[key(ng,a0,b0)]:1.,zn:1.},1. if z is None else 1.)
                if z is not None: P.le({z:1.,zn:-1.},0.)
                rec.append((pk,t,de.copy(),list(ng),dict(Fn),zn)); Fp=Fn; z=zn; dc=de
            r0=rho(dc)
            for a,b in list(openchk):
                if r0[a,b]<=0: continue
                zz=P.var(0,1,1); P.le({Fp[key(ng,a,b)]:1.,zz:1.},1.); D={smax:-1.,zz:-BIG,z:-BIG}; Sterm(dc,r0,ng,Fp,a,b,D,1.); P.le(D,0.)
            if not ch:   # leaf: the pair must be closed by the end or S at the end is still <= smax
                for (a,b) in {(ng[a],ng[b]):(a,b) for a,b in pr}.values():
                    if r0[a,b]>0:
                        D={smax:-1.,z:-BIG}; Sterm(dc,r0,ng,Fp,a,b,D,1.); P.le(D,0.)
            walk(ch,dc,ng,Fp,z,pk)
    F0={(0,0):P.var(1,1)}
    walk(tree,np.zeros((K,K)),[0]*K,F0,None,())
    M=sp.csr_matrix((P.v,(P.r,P.c)),shape=(P.nr,P.n)); c=np.zeros(P.n); c[smax]=1
    t0=time.time(); R=milp(c,constraints=LinearConstraint(M,-np.inf,P.rub),bounds=Bounds(P.lb,P.ub),integrality=P.int,options=dict(time_limit=tl,mip_rel_gap=gap))
    if verbose: print('vars',P.n,'rows',P.nr,'time %.1f'%(time.time()-t0),R.message)
    val=R.x[smax] if R.x is not None else np.nan; bd=R.mip_dual_bound
    return (val,bd,R,rec) if ret else (val,bd)
def show(R,rec,m,every=1):
    last=None
    for (pk,t,d,g,F,z) in rec:
        if t%every: continue
        K=len(m); print(pk,t,'z%d'%round(R.x[z]),'d',' '.join('%d%d:%.2f'%(a,b,d[a,b]) for a in range(K) for b in range(a,K) if d[a,b]>0),'| F',' '.join('%d%d:%.2f'%(a,b,R.x[F[(min(g[a],g[b]),max(g[a],g[b]))]]) for a in range(K) for b in range(a,K)))
if __name__=='__main__':
    b=float(sys.argv[1]) if len(sys.argv)>1 else 2.05
    for n in (10,20,40):
        # star of a small set on the bulk
        print('star steps',n,solve(b,[.01,.99],[((0,),(1,),1.05,n,[])],verbose=True),'1-zeta',1-np.sqrt(1-2/b))
