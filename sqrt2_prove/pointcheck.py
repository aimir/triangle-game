# direct pointwise test of (C1)-(C3) at point pairs: LP-free, exact piecewise-linear 2-variable feasibility by scanning vertices
import numpy as np, sys, itertools
from scipy.optimize import linprog
tok=open(sys.argv[1]).read().split();I,J=int(tok[0]),int(tok[1]);v=np.array(tok[2:],float)
a=v[:I+1];z=v[I+1:I+J+2];p=v[I+J+2:2*I+J+3];L=v[2*I+J+3:].reshape(I+1,J+1)
Q=np.r_[0,np.cumsum((p[1:]+p[:-1])/2*np.diff(a))]
def pt(x,w):
    i=min(np.searchsorted(a,x,'right')-1,I-1);P=np.interp(x,a,p);N=np.exp(-(Q[i]+(x-a[i])*(p[i]+P)/2))
    cs=[i]+([i-1] if x==a[i] and i>0 else []);j=min(np.searchsorted(z,w,'right')-1,J-1);rs=[j]+([j-1] if w==z[j] and j>0 else [])
    u=(x-a[i])/(a[i+1]-a[i]);t=(w-z[j])/(z[j+1]-z[j]);lam=(1-u)*(1-t)*L[i,j]+u*(1-t)*L[i+1,j]+(1-u)*t*L[i,j+1]+u*t*L[i+1,j+1]
    g=[]
    for c in cs:
        for r in rs:
            U=(x-a[c])/(a[c+1]-a[c]);T=(w-z[r])/(z[r+1]-z[r])
            g.append((((L[c+1,r]-L[c,r])*(1-T)+(L[c+1,r+1]-L[c,r+1])*T)/(a[c+1]-a[c]),((L[c,r+1]-L[c,r])*(1-U)+(L[c+1,r+1]-L[c+1,r])*U)/(z[r+1]-z[r])))
    return dict(a=x,z=w,nu=w*N,p=P,G=(1-x)**2/2-lam,g=g)
def slack(s,t):
    # maximise e s.t. all inequalities hold with slack e
    A=[];b=[]
    def le(h,k,r):A.append([h,k,1]);b.append(r)
    le(1,1,1-t['nu']*s['a']-s['nu']*t['a'])
    for ga,gz in s['g']:le(-s['z']*gz/s['G'],1,1-t['nu']*(1+ga+s['z']*s['p']*gz))
    for ga,gz in t['g']:le(1,-t['z']*gz/t['G'],1-s['nu']*(1+ga+t['z']*t['p']*gz))
    if s['z']==1:le(-1,0,-s['p']*s['G']*t['nu'])
    if t['z']==1:le(0,-1,-t['p']*t['G']*s['nu'])
    r=linprog([0,0,-1],A_ub=A,b_ub=b,bounds=[(0,None),(0,None),(None,1)]);return r.x[2],r.x[:2]
if __name__=='__main__':
    for q in [(.51875,1,.48,1),(.52,1,.48125,1),(.52,1,.48,1),(.44,1,.805,1),(.44,1,.76,1),(.38,1,.8406,.955),(.0,1,.6,.29),(.4,1,.6806,.975),(.47,1,.67,.9968),(.3575,1,.85,.945)]:
        s,t=pt(*q[:2]),pt(*q[2:]);print(q,'G',round(s['G'],4),round(t['G'],4),'slack %.7f h,k %s'%(slack(s,t)[0],slack(s,t)[1]))
    rng=np.random.default_rng(1);m=(9,)
    ex=[x for x in np.r_[a,a[:-1]+1e-9,(a[1:]+a[:-1])/2] if x<.99];ez=np.r_[z,(z[1:]+z[:-1])/2];S=[pt(x,w) for x in ex for w in ez];S=[s for s in S if s['G']>0];print(len(S),'points')
    top=[s for s in S if s['z']==1];n=0
    for s in top:
        for t in top:
            e=slack(s,t)[0];n+=1
            if e<m[0]:m=(e,s['a'],s['z'],t['a'],t['z'])
    print('min slack over',n,'pairs with z=z\'=1:',m)
