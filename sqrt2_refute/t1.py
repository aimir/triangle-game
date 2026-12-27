import numpy as np,time
from fluidlp import *
# sanity: single small star on R
m=[.02,.98]; steps=[(0,1,.02*.05)]*18; cls=[[0,1]]*18
for b in (1.98,2,2.02): t0=time.time();print(b,solve(m,steps,cls,b),time.time()-t0)
