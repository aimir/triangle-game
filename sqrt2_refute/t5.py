import numpy as np,time
from r1 import two
from ccp import *
for order in ('BB','AB'):
    S=two(order=order,k=3,ny=2,nu=4,pb=1)
    for bm,um,c,R in ((.1,.05,.25,.1),(.2,.08,.3,.02),(.15,.1,.2,.05)):
        k=S.K-5;m=np.array([um,um,bm,bm,R]+[(1-2*um-2*bm-R)/k]*k);u=np.zeros(S.npar)
        for p in S.ph:
            for x,y,q in p: u[q]=m[x]*(c/k if x in(2,3) else .52)
        t0=time.time();z,x,h=breaker(S,m,u,2.01,verbose=0);print(order,bm,um,c,R,'T',S.T,'no exhaustion: z',np.round(h,4),round(time.time()-t0,2))
        out=[]
        for t in range(2,S.T+1,2):
            q=('X',*S.plays[t-1][0],t);z,x,h=breaker(S,m,u,2.01,q);out.append((q[1:],round(z,4),len(h)))
        print('   X',out,round(time.time()-t0,2))
