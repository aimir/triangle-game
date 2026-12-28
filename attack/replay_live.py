"""Independent replay of a placement found for a menu.py tree (corrected launch rule).  Takes only the tree and the F values; decides itself which pairs are open and which plays can be
reached (a play can start iff the pair of the play before was open at the start of that play's last step), recomputes S and the budget with 20 substeps from (d,F).
usage: replay_live.py beta trunk x y star_steps trunk_steps seconds factor"""
import sys
import numpy as np, menu
from ptree import Tree
be=float(sys.argv[1]);kind=sys.argv[2];x,y=map(float,sys.argv[3:5]);n,j0=map(int,sys.argv[5:7]);tl=float(sys.argv[7]);f=float(sys.argv[8]);m=[x,y,1-x-y,0.,0.,0.];K=6;M=np.array(m)
A,B={'XX':((0,),(0,)),'XY':((0,),(1,)),'XR':((0,),(2,))}[kind];A=A+tuple(3+a for a in A);B=B+tuple(3+b for b in B)
p,q=sum(m[a] for a in A),sum(m[b] for b in B);ma=max(p,q);sm=p+q;dc=1/be if kind=='XX' else (1-np.sqrt(1-2*sm/be))/sm;c=dc*ma*f;nd=[]
for i in reversed(range(1,j0+1)): nd=[(A,B,c/j0/ma,1,menu.menu(m,n)+(menu.macro(m,n) if i==j0 else [])+nd,2 if i==j0 else False)]
T=Tree(be,m,nd,live=True,vmin=menu.VM);v,b=T.solve(tl,5e-3)
seg={}
for (pk,t,d,g,F,z) in T.rec: seg.setdefault(pk,[]).append((d,np.array([[T.x[F[T.key(g,a,b)]] for b in range(K)] for a in range(K)])))
node={}
def reg(nodes,path):
    for i,a in enumerate(nodes): node[path+(i,)]=a;reg(a[4],path+(i,))
reg(nd,())
rho=lambda d:np.maximum(0,1-be*(d*M)@d)
def Smat(d,F): X=(d*M)@np.where(rho(d)>1e-12,F,0);return X+X.T
state={():(np.zeros((K,K)),np.ones((K,K)),True)};Smax=0;over=0;up=0;free=0.;seen=skipped=0
for pk in sorted(node,key=len):
    if pk[:-1] not in state: continue
    d0,F0,reach=state[pk[:-1]];a_,b_=node[pk][:2];tiny=m[a_[0]]==0 or m[b_[0]]==0;pr=[(a,b) for a in a_ for b in b_ if (tiny or m[a]*m[b]>0)]
    if pk not in seg: skipped+=1;continue
    acc=0.;last=reach
    for d1,F1 in seg[pk]:
        r=rho(d0);op=[(a,b) for a,b in pr if F0[a,b]>1e-7 and r[a,b]>1e-9];last=reach and bool(op)
        if not last: break
        seen+=1;S=Smat(d0,F0);Smax=max(Smax,max(S[a,b] for a,b in op));up=max(up,(F1-F0).max())
        if tiny: t=a_[0] if m[a_[0]]==0 else b_[0];o=[k for k in range(K) if k!=t];free=max(free,abs((F1-F0)[np.ix_(o,o)]).max())
        bud=sp=0.
        for j in range(20):
            s=(j+.5)/20;d=d0+(d1-d0)*s;F=F0+(F1-F0)*s;R=rho(d);S=Smat(d,F);dd=(d1-d0)/20;dF=(F0-F1)/20
            if tiny: t=a_[0] if m[a_[0]]==0 else b_[0];bud+=be*((1-S[t])*M*dd[t]).sum();sp+=(M*R[t]*dF[t]).sum()
            else: W=np.outer(M,M)/2;bud+=be*((1-S)*W*dd).sum();sp+=(W*R*dF).sum()
        acc+=(sp-bud)/abs(bud);over=max(over,acc);d0,F0=d1,F1
    state[pk]=(d0,F0,last)
print('beta %g trunk %s x %.2f y %.2f: program value %.4f bound %.4f | replay: largest S at an open played pair %.4f, largest cumulative overspending %.3f step budgets, largest rise of F %.1e, uncharged change of other pairs in star plays %.1e, %d steps reached, %d plays not modelled'%(be,kind,x,y,v,b,Smax,over,up,free,seen,skipped))
