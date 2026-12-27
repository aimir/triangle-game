import numpy as np
import tree
from tree import *
tree.LSETS=0
ph=[[(a,b,q)] for q,(a,b) in enumerate([(1,3),(4,5),(2,4),(1,2),(5,2)])];m=np.array([.082,.59,.082,.082,.082,.082]);m/=m.sum();u0=np.array([.00027002,.00078063,.0001076,.00361223,.00119993])
for sc in (1.,2.,4.):
  u=u0*sc
  for n in (4,8):
    B=Tree(6,ph,[n]*5,None,1);g=B.geo(m,u,2.);Q=g[4][-1];B.smin=.3*Q;tree.TOL=1e-3*B.smin
    for st in (0,1,2):
        z,X,y,h=B.run(m,u,2.,None,60,1e-4,start=st);print(sc,n,'Q %.2e'%Q,'start',st,np.round(h,3)[:12],'final',round(float(h[-1]),4) if h else None,len(h))
print('ideal bound -(1+xb^2/Q):',-(1+(g[7][-1]@m)**2/Q))
