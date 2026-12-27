import numpy as np,time
from tree import *
def norm(m): m=np.array(m,float);return m/m.sum()
C=[([(3,2),(5,2),(4,5)],None,[.084,.056,.061,.018,.162,.619],[.0071,.0199,.0987]),
([(1,1),(0,1),(3,2)],None,[.189,.153,.05,.243,.364],[.0075,.0695,.009]),
([(0,2),(3,3),(1,0),(3,0),(0,2)],None,[.308,.332,.223,.136],[.0164,.0239,.0201,.0425,.0211]),
([(2,0),(0,1),(3,0),(0,1)],[-1,0,1,0],[.071,.382,.024,.523],[.0028,.0297,.0286,.0384]),
([(0,0),(1,0),(0,2)],None,[.162,.31,.528],[.0189,.0627,.037])]
for pl,par,m,u in C:
    m=norm(m);u=np.array(u);ph=[[(a,b,q)] for q,(a,b) in enumerate(pl)];t0=time.time()
    n=mesh(len(m),ph,m,u,2.,.5,60);B=Tree(len(m),ph,n,par,1);z=B.solve(m,u,2.)[0];r=exhaust(B,m,u,2.,stop=-1)
    print(pl,'T',B.T,'none %.3f'%z,'exhaustion %.3f'%r[0],[(t,a,b,round(float(q),2)) for t,a,b,q in sorted(r[2],key=lambda q:q[3])[:3]],round(time.time()-t0,1),flush=True)
