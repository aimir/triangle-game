# Plan of recheck.py (separate choice per neighbour type) at beta = 2.0001 with I, J of mass 1e-4, for decreasing steps. arg: step
import sys
from massopt import go
h=float(sys.argv[1]);print('step',h,go(2.0001,1e-4,[.1694,.0482,.6438,.7863,.0192,.0927,.62],h=h),flush=True)
