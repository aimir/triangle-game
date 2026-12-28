import time  # best placement (treelp.py) against a simplified form of the schedule of fail8.cpp; prints refinement, (value, bound), seconds
from treelp import *
m=[.4258,.0011,.3677,.2054]  # L, s, J, B
for h in (1,2):
    t=((2,),(1,3),.57,4*h,[((1,),(2,),.6,3*h,[((1,),(0,3),.9,5*h,[((1,),(3,),4.5,8*h,[])]) , ((1,),(0,),.35,3*h,[((1,),(0,3),1.15,6*h,[((1,),(3,),4.5,8*h,[])])])])])
    s=time.time();print(h,solve(2.005,m,[t],openchk=[(1,3),(0,1),(1,2)],tl=50),round(time.time()-s),flush=True)
