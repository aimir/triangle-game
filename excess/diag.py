import numpy as np,sys
import recheck as R
b,x,mI0,mJ0,pI,pJ,L,h=2.02,.56,.25,.06,.52,.78,6,.002
mk,mi,keep=.002,1e-5,2e-3
m=[0,mi,mi]+[mI0]+[mk/L]*L+[mJ0]+[mk/L]*L;m[0]=1-sum(m);s=R.M(b,m);np.set_printoptions(precision=3,suppress=True,linewidth=180)
for base,p in((3,pI),(4+L,pJ)):
    t0=1-p;lev=[p]+[min(p,1.001-(t0+k*(x-t0)/L)) for k in range(L)];cur=[0.]*(L+1);sw=None;stop=False
    while not stop and any(c<l-1e-12 for c,l in zip(cur,lev)):
        for a in range(L+1):
            if cur[a]<lev[a]-1e-12:
                q=min(h,lev[a]-cur[a]);blk=s.W[base:base+L+1,base:base+L+1].min()
                if blk<=keep and sw is None: sw=cur[0]
                if not s.play(base+a,0,q,None if blk>keep else 0.): stop=True;break
                cur[a]+=q
    r=base;print('block',base,'levels',np.array(cur),'switch to th=0 at',sw,'stopped',stop)
    print('  open: B %.3f, R_I0 %.3f, R_J0 %.3f; U %.3f; own capacity used beta(p-p^2/2)=%.3f; masses B %.3f RI %.3f RJ %.3f'%(s.W[r,0],s.W[r,3],s.W[r,4+L],(s.m*s.W[r]).sum(),b*(cur[0]-cur[0]**2/2),m[0],mI0,mJ0))
