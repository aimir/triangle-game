import sys
from treelp import *
b=float(sys.argv[1]); 
def chain(cuts,ns,last,ls):   # J x B in segments, at every cut Maker may switch to the star i x B
    def rec(k):
        kids=[((1,),(2,),1.3,ls,[])]
        if k+1<len(cuts): kids.append(rec(k+1))
        return ((0,),(2,),cuts[k]-(cuts[k-1] if k else 0),ns,kids)
    return [rec(0)]
for ms in ([.86,.04],[.3,.1],[.5,.25],[.6,.2],[.4,.3],[.3,.3],[.7,.15]):
    m=ms+[1-sum(ms)]
    amax=(1-np.sqrt(max(0,1-2*(ms[0]+m[2])/b)))/(ms[0]+m[2])
    for h in (1,2):
        t=time.time();v=solve(b,m,chain([amax*x for x in (.6,.8,.95,1.1)],3*h,1.2,13*h),openchk=[(0,1)],tl=60)
        print('beta',b,'m',[round(x,3) for x in m],'h',h,'val %.4f bound %.4f'%v,'1-zeta %.3f'%(1-np.sqrt(1-2/b)),'%.0fs'%(time.time()-t),flush=True)
