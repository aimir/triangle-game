# Referee: pointwise best slack e(s,s') = max over h,h' of the smallest slack in (C1)-(C3) (LP), minimised over S x S by local search.
import numpy as np, sys
from scipy.optimize import linprog
tok=open(sys.argv[1]).read().split();I,J=int(tok[0]),int(tok[1]);v=np.array(tok[2:],float)
a=v[:I+1];z=v[I+1:I+J+2];p=v[I+J+2:2*I+J+3];L=v[2*I+J+3:].reshape(I+1,J+1);P=np.r_[0,np.cumsum((p[1:]+p[:-1])/2*np.diff(a))]
def pt(A,Z):
    c0=[c for c in range(I) if a[c]<=A<=a[c+1]];r0=[r for r in range(J) if z[r]<=Z<=z[r+1]];g=[]
    for c in c0:
        for r in r0:
            ha=a[c+1]-a[c];hz=z[r+1]-z[r];u=(A-a[c])/ha;w=(Z-z[r])/hz
            G=(1-A)**2/2-(L[c,r]*(1-u)*(1-w)+L[c+1,r]*u*(1-w)+L[c,r+1]*(1-u)*w+L[c+1,r+1]*u*w)
            g.append((-(1-A)-((L[c+1,r]-L[c,r])*(1-w)+(L[c+1,r+1]-L[c,r+1])*w)/ha,-((L[c,r+1]-L[c,r])*(1-u)+(L[c+1,r+1]-L[c+1,r])*u)/hz))
    c=c0[0];pp=np.interp(A,a,p);return A,Z,Z*np.exp(-(P[c]+(A-a[c])*(p[c]+pp)/2)),pp,G,g
def slack(q):
    s,t=pt(q[0],q[1]),pt(q[2],q[3])
    if s[4]<=1e-7 or t[4]<=1e-7:return 1.
    M=[[1,1,1]];b=[1-t[2]*s[0]-s[2]*t[0]]
    for x,y,k in((s,t,0),(t,s,1)):
        for ga,gz in x[5]: # h'-h*(-Z gz/G) <= 1-nu' a+nu' ga+Z gz p nu'
            r=[0,0,1];r[1-k]=1;r[k]=x[1]*gz/x[4];M.append(r);b.append(1-y[2]*x[0]+y[2]*ga+x[1]*gz*x[3]*y[2])
        if x[1]==1:
            r=[0,0,1];r[k]=-1;M.append(r);b.append(-x[3]*x[4]*y[2])
    return -linprog([0,0,-1],A_ub=M,b_ub=b,bounds=[(0,None),(0,None),(None,1)],method='highs').fun
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0);best=[]
def rnd():
    A=rng.choice(a[:-1]) if rng.random()<.5 else rng.random()*.98;Z=1. if rng.random()<.6 else(rng.choice(z) if rng.random()<.5 else rng.random());return [A,Z]
n0=int(sys.argv[3]) if len(sys.argv)>3 else 6000
c=[(slack(q),q) for q in (rnd()+rnd() for _ in range(n0))];c.sort(key=lambda x:x[0])
for f,q in c[:25]:
    st=.03
    while st>1e-6:
        im=False
        for _ in range(24):
            r=list(q);k=rng.integers(4);r[k]+=st*rng.normal();r[0]=min(max(r[0],0),.9899);r[2]=min(max(r[2],0),.9899);r[1]=min(max(r[1],0),1.);r[3]=min(max(r[3],0),1.)
            if rng.random()<.3:k=rng.choice([0,2]);r[k]=a[np.argmin(abs(a-r[k]))] if r[k]<.985 else r[k]
            g=slack(r)
            if g<f:f,q,im=g,r,True
        if not im:st/=3
    best.append((f,q))
best.sort(key=lambda x:x[0]);print('%-60s min slack found %.4e at'%(sys.argv[1][-60:],best[0][0]),np.round(best[0][1],6).tolist())
