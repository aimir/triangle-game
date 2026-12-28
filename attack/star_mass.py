import sys,time
from ptree import *
for b in (2.0,2.02):
  for x in (0.,.01,.03,.05,.1,.2,.3,.5):
    r=[]
    for n in (20,40):
        T=Tree(b,[x,1-x],[((0,),(1,),1.05,n,[])]);r.append('%.4f/%.4f'%T.solve(40))
    F=T.rec[int(n*.5)];print(b,x,*r,'mid F',{q:round(T.x[v],2) for q,v in F[4].items()},flush=True)
