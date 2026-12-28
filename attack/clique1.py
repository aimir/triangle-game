"""As clique.py (trunk grid aligned with the exact closing level l = x/beta, j0 trunk steps up to it) with the single attack 'tiny star from X into B', launched after every trunk step.  No joint plays.
usage: clique1.py beta k j0 x [x ...]
Hand value when all trunk claims go into X x X: 1-sqrt(zeta^2+(x/beta)^2)"""
from live import *
be=float(sys.argv[1]);k=int(sys.argv[2]);j0=int(sys.argv[3]);z2=max(0,1-2/be)
for x in map(float,sys.argv[4:]):
    b=1-x;m=[x,b,0.];n=20*k;t0=time.time();S=lambda:[((2,),(1,),1.05/b,n,[])];r=[]
    for name,ds in (('closing level tuned',(.002,.005,.01,.02,.04)),('one step late',(1./j0,))):      # the trunk ends at level (x/beta)(1+dl)
        r.append(min(solve(be,m,(0,2),(0,2),x/be*(1+dl)/j0,j0,(lambda i:S()),js=[j0],tl=5)[:2]+(dl,) for dl in ds))
    print('beta %g x %.2f star step %.4f trunk steps %d: closing level tuned: value %.4f bound %.4f (dl %.3f), one step late: %.4f   hand value %.4f, tiny star %.4f'%((be,x,1.05/n,j0)+r[0]+(r[1][0],1-np.sqrt(z2+(x/be)**2),1-np.sqrt(z2))),flush=True)
