"""ptree.py against smallcase/treelp.py on the same trees, with nothing but the played pairs tested (treelp tests extra pairs after every edge, ptree only at leaves).
usage: compare.py path-of-smallcase"""
import sys
sys.path.insert(1,sys.argv[1]);sys.dont_write_bytecode=True
import numpy as np, ptree, treelp
def chain(cuts,n,ls):
    def rec(k): return ((0,),(2,),cuts[k]-(cuts[k-1] if k else 0),n,[((1,),(2,),1.3,ls,[])]+([rec(k+1)] if k+1<len(cuts) else []))
    return [rec(0)]
b=2.02
for x,y in ((.5,.25),(.3,.1),(.3,.3),(.1,.1)):
    m=[x,y,1-x-y];a=(1-np.sqrt(1-2*(1-y)/b*(1 if 2*(1-y)<b else 0)))/(1-y)
    for h in (1,2):
        tr=chain([a*c for c in (.6,.8,.95,1.1)],3*h,13*h);u=treelp.solve(b,m,tr,tl=15);v=ptree.value(b,m,tr,tl=15)
        print('masses %.2f %.2f %.2f steps x%d: treelp %.4f, ptree %.4f'%(*m,h,u[0],v[0]),flush=True)
