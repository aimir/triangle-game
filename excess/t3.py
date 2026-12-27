import sys
from attack3 import run
b,x,a,c,h=map(float,sys.argv[1:6]);run(b,x,a,c,.002,1e-5,h=h,margin=.002)
