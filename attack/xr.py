"""Cells of menu.py that ran into the time limit: chosen closing levels (factor on the level of 'all claims on the pair'), long limit.
environment: OWN=1 handicapped Breaker; ML = level of the second macro play; ALLM=1: that play may start after every trunk step
usage: xr.py beta trunk x y star_steps trunk_steps seconds factor [factor ...]"""
import menu,sys,time,os
import numpy as np
from ptree import *
be=float(sys.argv[1]);kind=sys.argv[2];x,y=map(float,sys.argv[3:5]);n,j0=map(int,sys.argv[5:7]);tl=float(sys.argv[7]);m=[x,y,1-x-y]+[0.]*3
A,B={'XX':((0,),(0,)),'XY':((0,),(1,)),'XR':((0,),(2,)),'XA':((0,),(1,2))}[kind];A=A+tuple(3+a for a in A);B=B+tuple(3+b for b in B)
p,q=sum(m[a] for a in A),sum(m[b] for b in B);ma=max(p,q);sm=p+q;dc=1/be if kind=='XX' else (1-np.sqrt(max(0,1-2*sm/be)))/sm
for f in map(float,sys.argv[8:]):
    c=dc*ma*f;nd=[];t=time.time()
    for i in reversed(range(1,j0+1)): nd=[(A,B,c/j0/ma,1,menu.menu(m,n)+(menu.macro(m,n) if i==j0 or os.environ.get('ALLM') else [])+nd,2 if i==j0 else False)]
    v,b=Tree(be,m,nd,live=True,vmin=menu.VM).solve(tl,5e-3);print('beta %g trunk %s x %.2f y %.2f star steps %d trunk steps %d closing level %.4f (factor %g): value %.4f bound %.4f %.0fs'%(be,kind,x,y,n,j0,c,f,v,b,time.time()-t),flush=True)
    if v<=menu.VM+1e-4: break
