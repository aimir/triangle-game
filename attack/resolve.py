import sys
from ptree import *
b=2.02
for x in (.2,.3,.5):
    f=(1-x)**2;phi=min(1,f*1.03)
    # type 0 plus, 1 minus, 2 tiny special. s star on all to level x, resolve, then star on plus
    for n in (20,40):
        base=[((2,),(0,1),x,n//2,[((2,),(0,1),1.05-x,n,[])])]
        res=[((2,),(0,1),x,n//2,[('R',2,phi,(0,),(1,),[((2,),(0,),(1.05-x)/phi,n,[])])])]
        print(x,n,'unresolved',value(b,[phi,1-phi,0.],base,special=[2]),'resolved',value(b,[phi,1-phi,0.],res,special=[2]),flush=True)
