# best plans of each family: mesh refinement at beta=2, and smallest beta at which Breaker (no exhaustion escape) survives all conditions from 20% of the final credit on
import numpy as np,time
import tree
from tree import *
tree.LSETS=0
P=[('single star y=.5',[(0,1)],None,[.01,.5,.49],[.0084]),
('SEARCH a',[(0,3),(3,3),(1,3)],None,[.012,.017,.065,.906],[.0106,.0251,.0095]),
('SEARCH b',[(1,0),(3,2),(2,0)],None,[.856,.019,.1,.025],[.0161,.0036,.0171]),
('SEARCH tree',[(3,0),(0,3),(1,3),(3,1),(1,3),(2,1),(3,3)],[-1,0,1,1,3,1,2],[.026,.381,.014,.579],[.0139,.0052,.0495,.0948,.0381,.0015,.0186]),
('FORCED BB',[[(2,5,0),(3,5,1)],[(2,6,2),(3,6,3)],(0,2),(1,3)],None,[.042,.06,.154,.161,.116,.23,.237],[.0281,.0294,.0281,.0294,.0128,.0181]),
('FORCED SH',[(2,5),(0,2),(1,2)],None,[.096,.025,.127,.179,.065,.507],[.0445,.0328,.0071]),
('SELF',[(2,5),(0,2),(0,0)],None,[.129,.062,.07,.139,.257,.344],[.0167,.0318,.0035]),
('TREE',[(2,5),(2,6),(0,2),(1,4),(2,4),(0,1)],[-1,0,1,1,1,2],[.028,.113,.178,.052,.145,.098,.385],[.0254,.0254,.0043,.0172,.0272,.0043])]
for name,pl,par,m,u in P:
    t0=time.time();m=np.array(m);m/=m.sum();u=np.array(u);K=len(m);ph=[];q=0
    for p in pl:
        if isinstance(p,list): ph.append(p);q=max(c for *_,c in p)+1
        else: ph.append([(p[0],p[1],q)]);q+=1
    n0=mesh(K,ph,m,u,2.,.6,80,.15);r=[]
    for k in (1,2,3): r.append(round(float(Tree(K,ph,[k*a for a in n0],par,1).solve(m,u,2.)[0]),3))
    B=Tree(K,ph,n0,par,1);Q=B.geo(m,u,2.)[4].max();B.qdrop=.2*Q;lo,hi=1.,2.
    for _ in range(7):
        b=(lo+hi)/2;z=B.solve(m,u,b)[0]
        if z<0: hi=b
        else: lo=b
    print(name,'T',B.T,'Q %.3f'%Q,'z at refinement 1,2,3:',r,'beta needed after 20%% of credit: %.3f'%hi,round(time.time()-t0,1),flush=True)
