# discrete certificate version: nodes M_k, v=-N' linear between nodes, E=-W' linear between nodes; all conditions with upper bounds on cells
import numpy as np,time,sys
T=float(sys.argv[1]);n=int(sys.argv[2]);seed=int(sys.argv[3])
K=14;kn=np.linspace(0,1,K)**.7;u=np.linspace(0,1,n+1);grid=1-(1-u)**1.0
def ev(x,full=False):
    X=x[-1];M=grid*X;p=np.interp(M,kn*X,np.abs(x[:-1]));d=np.diff(M)
    ly=np.r_[0,np.cumsum((p[1:]+p[:-1])/2*d)];v=p*np.exp(-ly);y=1-np.r_[0,np.cumsum((v[1:]+v[:-1])/2*d)]
    if y[-1]<=1e-6:return (-1,) if full else -1
    Y=y[:-1];Mp=M[1:];vm=np.maximum(v[1:],v[:-1])/y[1:];S=np.outer(Mp,Y)+np.outer(Y,Mp);A=(1-S)/Y[None,:];R=np.outer(Y,1/Y);G=.34*(1-M/X)**2
    for it in range(300):
        q=vm*G[:-1];e=(A-R*q[None,:]).min(1);E=np.r_[e[0],np.minimum(e[1:],e[:-1]),e[-1]];Gn=np.maximum(np.r_[np.cumsum(((E[1:]+E[:-1])/2*d)[::-1])[::-1],0],0);dd=abs(Gn-G).max();G=.6*G+.4*Gn
        if dd<1e-8:break
    q=vm*G[:-1];o=np.outer(Y,q);v1=max((S+o+o.T-1).max(),0);v3=max(-E.min(),0);val=Gn[0]-2*(v1+v3)-dd
    return (val,M,v,y,Gn,E,v1,v3) if full else val
r=np.random.default_rng(seed);x=np.array([.74,1.08,1.28,1.49,1.73,2.02,2.38,2.88,3.55,4.58,6.13,9.32,17.34,59.6,.985]);f=ev(x);t0=time.time();s=.1;m=0
while time.time()-t0<T:
    z=x.copy();i=r.integers(0,K+4)
    if i<K:z[i]*=np.exp(s*r.normal())
    elif i==K:z[-1]=min(.999,1-(1-z[-1])*np.exp(s*r.normal()))
    else:z[:-1]*=np.exp(s*r.normal()*np.exp(-((kn-r.random())/.2)**2))
    g=ev(z);m+=1
    if g>f:x,f=z,g;s=min(s*1.5,.5)
    else:s=max(s*.97,1e-3)
v=ev(x,True);print('n',n,'evals',m,'beta %.4f X %.4f y(X) %.4f viol %.1e %.1e minE %.4f'%(1/f,x[-1],v[3][-1],v[6],v[7],v[5].min()));pass
# usage: vert_search.py seconds n seed [table file]; random search, not part of the proof; the table is checked by vert_exact.py
if len(sys.argv)>4:
    Q=10**9;V=np.ceil(v[2]*Q).astype(int);E=np.floor(v[5]*(1-1e-5)*Q-300).astype(int)
    open(sys.argv[4],'w').write('%d %s %d\n'%(n,round(v[1][-1],6),Q)+'\n'.join('%d %d'%t for t in zip(V,E))+'\n')
