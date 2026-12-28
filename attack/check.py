"""Independent check of a placement found by ptree.py: every root-to-leaf path is replayed with 20 sub-steps per step, F interpolated linearly, all quantities
recomputed from (d, F) by separate code (matrix formulas, no program variables).  Reports the largest overspending of the budget (cumulative, in units of the
budget of one step) and the largest S at which a played pair is open.   usage: check.py file [k]   (best tree of a search output, steps refined by k)"""
import sys
import numpy as np
from refine import load,tree,ref
from ptree import Tree
def dense(T,g,F): return np.array([[T.x[F[T.key(g,a,b)]] for b in range(T.K)] for a in range(T.K)])
def replay(T,sub=20):
    m=T.m;K=T.K;be=T.beta;st={};worst=0.;Smax=0.;nseg=0;used=0.
    byp={}
    for (pk,t,d,g,F,z) in T.rec: byp.setdefault(pk,[]).append((d,dense(T,g,F),0 if z is None else round(T.x[z])))
    for pk in sorted(byp,key=len):
        par=pk[:-1]
        while par and par not in byp: par=par[:-1]
        d0,F0,z0=byp[par][-1] if par else (np.zeros((K,K)),np.ones((K,K)),0);skipped=(par!=pk[:-1])
        over=0.
        for (d1,F1,z1) in byp[pk]:
            if z0: break
            if skipped: F0=np.where(F0>0,F0,F0)
            pl=(d1-d0)>1e-14;A,B=np.where(np.triu(pl));tiny=any(m[a]==0 or m[b]==0 for a,b in zip(A,B) if not(m[a]==0 and m[b]==0)) and all(m[a]==0 or m[b]==0 for a,b in zip(A,B))
            t_=None
            if tiny: t_=[x for x in set(A)|set(B) if m[x]==0][0]
            budget=spent=0.
            for j in range(sub):
                s0,s1=j/sub,(j+1)/sub;sm=(s0+s1)/2;d=d0+(d1-d0)*sm;F=F0+(F1-F0)*sm;rho=np.maximum(0,1-be*(d*m)@d);Fb=np.where(rho>1e-12,F,0);TT=(d*m)@Fb;S=TT+TT.T
                dd=(d1-d0)/sub;dF=(F0-F1)/sub
                if tiny:
                    budget+=sum(be*(1-S[t_,k])*m[k]*dd[t_,k] for k in range(K) if m[k]>0);spent+=sum(m[k]*rho[t_,k]*dF[t_,k] for k in range(K) if m[k]>0)
                else:
                    W=np.outer(m,m)/2;budget+=(be*(1-S)*W*dd).sum();spent+=(W*rho*dF).sum()
                if j==0:
                    for a,b in zip(A,B):
                        if F0[a,b]>1e-9 and rho[a,b]>1e-9 and (m[a]>0 or m[b]>0): Smax=max(Smax,S[a,b])
            ref_=abs(budget)+1e-15;over+=(spent-budget)/ref_;worst=max(worst,over);nseg+=1
            d0,F0,z0=d1,F1,z1
    return worst,Smax,nseg
if __name__=='__main__':
    k=int(sys.argv[2]) if len(sys.argv)>2 else 1
    v,beta,g,h=load(sys.argv[1])[0];m,t,sp=tree(g)
    T=Tree(beta,m,ref(t,k),special=sp);val=T.solve(30,2e-3);w,S,n=replay(T)
    print(h[:80].strip(),'| steps/%d'%k,'MILP value %.4f bound %.4f | replay: largest S at an open played pair %.4f, largest cumulative overspending %.3f step budgets, %d steps'%(*val,S,w,n))
