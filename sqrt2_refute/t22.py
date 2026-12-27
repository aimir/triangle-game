# diagnosis of the huge values in replan.py
from replan import *
np.random.seed(0)
def dig(pl,m,rho,rest,label):
    m=np.array(m,float);m/=m.sum();K=len(m);ph=[[(a,b,q)] for q,(a,b) in enumerate(pl)];a,b=pl[0];u=np.r_[rho*(m[a]**2/2 if a==b else m[a]*m[b])/2,rest]
    B=build(K,ph,m,u,2.,1,Tmax=60)
    for st in (0,1,2):
        z,X,y,h=B.solve(m,u,2.,starts=(st,))
        if X is None: print(label,'start',st,'infeasible',z);continue
        g=B.geo(m,u,2.);W,pi,Sb,k,_,_=B.stars(m,g,B.Pm(X));f=B.fval(2.,Sb,k);v=B.true(m,u,2.,X,True);i=np.argsort(-v)[:4]
        print(label,'start',st,'z %.3f'%z,'t1',B.t1,[(int(B.rt[q]),int(B.ri[q]),''.join(str(int(c)) for c in B.rg[q]),'W-f %.2e'%(W-f)[q],'f %.3f S %.2f'%(f[q],Sb[q]),'Q %.1e'%g[4][B.rt[q]]) for q in i])
dig([(1,1),(2,2),(2,0)],[.309,.001,.691],3.82,[.0237,.1464],'A')
dig([(1,1),(0,0),(2,1)],[.146,.001,.853],2.41,[.0279,.0005],'B')
dig([(2,2),(4,1),(3,3),(4,1)],[.004,.006,.006,.739,.245],1.54,[.0037,.1036,.0012],'C')
dig([(1,1),(3,2)],[.061,.0004,.813,.125],2.34,[.0993],'D')
for m1 in (.003,.01,.03,.1,.2): dig([(1,1),(2,2),(2,0)],[.309,m1,.691],3.82,[.0237,.1464],'A m1=%g'%m1)
