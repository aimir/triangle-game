# self-play first phases of two former positives: value of exhausting it, fine meshes (later phases are cut anyway)
import numpy as np,time
import tree
from tree import *
exec(open('t14.py').read().split("for pl,par")[0].split("from tree import *")[1])
for q,stp in ((1,(3,6,12,24,48)),(4,(4,8,16,32,48))):
    pl,par,m,u=C[q];m=norm(m);u=np.array(u);a=pl[0][0];ph=[[(a,a,0)]]
    for ex in (0,1):
        tree.EXSTAR=ex
        for n in stp:
            t0=time.time();B=Tree(len(m),ph,[n],None,1);g=B.geo(m,u,2.);L=[]
            for t in range(max(1,int(.3*n)),n):
                c=B.cut(t,a,a);z=c.solve(m,u,2.,starts=(0,1,2))[0];L.append((round(float(z),2),t/n,round(float(g[7][t+1,a]),3)))
                if time.time()-t0>12: break
            L.sort();print('plan',q,'EXSTAR',ex,'steps',n,'level at end %.3f'%g[7][-1,a],'best (z, t/n, level)',L[:2],'forced share of pair at end %.3f'%(1-g[5][-1,a,a]),round(time.time()-t0,1),flush=True)
