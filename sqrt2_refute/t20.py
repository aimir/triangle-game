# the former positives: exhaustion escape with star-safety also right after the exhaustion, under mesh refinement; plus dominance of ideal=1
import numpy as np,time
import tree
from tree import *
exec(open('t14.py').read().split("for pl,par")[0].split("from tree import *")[1])
tree.EXSTAR=1
for pl,par,m,u in C:
    m=norm(m);u=np.array(u);ph=[[(a,b,q)] for q,(a,b) in enumerate(pl)];n0=mesh(len(m),ph,m,u,2.,.5,60);t0=time.time()
    for r in (1,2,3):
        B=Tree(len(m),ph,[r*k for k in n0],par,1);V=exhaust(B,m,u,2.,stop=-1);L=sorted(V[2],key=lambda q:q[3])[:2]
        print(pl,'refine',r,'T',B.T,'none %.2f'%B.solve(m,u,2.)[0],'exh %.3f'%V[0],[(t,a,b,round(float(q),2)) for t,a,b,q in L],round(time.time()-t0,1),flush=True)
        if time.time()-t0>18: break
