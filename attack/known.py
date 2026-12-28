"""Schedules that beat a particular rule, scored with Breaker's best answer (cross-check of ptree.py against known results)."""
from ptree import *
b=2.005
# fail8 (rule G reaches S = 1.500, bulk .2054): types L, s, J, B
m=[.4258,.0011,.3677,.2054]
for k in (1,2):
    t=((2,),(1,3),.57,4*k,[((1,),(2,),.6,3*k,[((1,),(0,3),.9,5*k,[((1,),(3,),4.5,8*k,[])]),((1,),(0,),.35,3*k,[((1,),(0,3),1.15,6*k,[((1,),(3,),4.5,8*k,[])])])])])
    print('fail8 schedule, steps x%d: best answer %.4f (bound %.4f); claims only on the played pair:'%((k,)+value(b,m,[t],tl=20)),'%.4f'%value(b,m,[t],tl=20,own=True)[0],flush=True)
# two simultaneous stars that beat rule 1c (masses .0147, .0050)
m=[.0147,.0050,.9803]
for n in (20,40): print('two simultaneous stars, %d steps: best answer %.4f (bound %.4f)'%((n,)+value(b,m,[((0,1),(2,),1.05/.9803,n,[])],tl=20)),flush=True)
# several stars of total mass .5 at different levels: claims only on the star's own bulk pairs are not enough
for q in (.3,.5):
    m=[.25,.25,.5];t=[((0,),(2,),q/.5,8,[((1,),(2,),1.05/.5,20,[]),((0,),(2,),(1.05-q)/.5,16,[])])]
    r=[value(b,m,t,tl=20,own=o) for o in (True,False)];print('stars of mass .25+.25, first to level %.1f: own pairs only %.4f, best answer %.4f (bound %.4f)'%(q,r[0][0],r[1][0],r[1][1]),flush=True)
