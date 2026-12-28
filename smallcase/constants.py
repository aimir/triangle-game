# Checks the finite list of inequalities (C1)-(C6) of smallactive.tex for given alpha, lambda and assumed bounds D, t, l2, valid for all beta in [2, B].
# Every function is replaced by its worst value on each cell of a grid (upper ends for increasing, lower ends for decreasing arguments), so apart from
# floating-point rounding (slack 1e-9) this is a proof, not a sampling. usage: python3 constants.py [alpha lam D t l2]
import sys,numpy as np
B=2.01;tiny=1e-9
def check(al,lam,D,t,l2,ne=160,nl=1400,nF=4000,th1=.02,say=True):
    n0=1-al;a=al*D;r0=1-B*a/n0;rNN=1-B*al/n0**2;om=1-2*lam*(1-a-t)+lam**2;C=1/(n0*r0);s=l2+a+t;ok=[]
    ok.append(('C1 rho>0',min(r0,rNN)));ok.append(('C2 phase 2 ends',l2-lam-al/(2*n0*(1-s))))
    wl=lambda X:np.minimum(om,C*(1-X)**2);we=lambda q:np.where(q<lam-1e-12,1-2*q*(1-a-t)+q*q,om)
    q=np.r_[np.linspace(0,lam,ne//2+1),np.linspace(lam,l2,ne//2+1)[1:]];X=np.linspace(0,1,nl+1)
    ok.append(('C3 t',t-al*max(l2,(X[1:]*wl(X[:-1])).max()/n0)))
    z0=n0*lam;R=2*(1-s)*n0/al;sg=n0*r0/(n0*r0+al)
    ok.append(('C4 N, phase 2',2*z0-1+lam*R));ok.append(('C5 N, phase 3',min(2*z0+sg*(1-z0-x)-(1-x)*om for x in(0,t))))
    # cells: upper bounds of X, z=nq, w, what
    k=X[:-1]<1-th1-1e-12;xu=np.r_[q[1:]+a,X[1:][k]];zu=np.r_[q[1:],X[1:][k]];w=np.r_[we(q[:-1]),wl(X[:-1][k])];h=np.r_[np.ones(ne),wl(X[:-1][k])]
    A=np.minimum(xu[:,None],zu[:,None]*w[None]+a*h[None]);g=1-A-A.T;H=np.minimum(h[:,None],h[None])
    c1=1-(1+a)*C*th1                      # 1-S >= c1*theta if the smaller theta is <= th1 (then that vertex is in phase 3)
    ok.append(('C6 1-S on the grid',g.min()));ok.append(('C6 tail',min(c1,1-th1-l2-a)))
    if min(v for _,v in ok)<=tiny: return (False,ok) if not say else (print(*ok,sep='\n'),False)[1]
    o=np.argsort(-H.ravel());Hs=H.ravel()[o];cm=np.minimum.accumulate(g.ravel()[o]);l=np.linspace(0,1,nF+1)
    j=np.searchsorted(-Hs,-l**2,side='right')-1;# cm: lower bound of 1-S over grid states with min(hat w)>=F
    tail=c1*l[:-1]/np.sqrt(C);grid=cm[np.maximum(j,0)][:-1];tl=np.where(l[:-1]**2<=C*th1**2,tail,np.inf)   # tail states only exist for F<=C th1^2
    with np.errstate(divide='ignore'): inc=np.maximum(l[1:]/grid,np.where(np.isinf(tl),0,np.where(l[:-1]>0,l[1:]/np.maximum(tl,1e-300),np.sqrt(C)/c1)))/nF
    E=np.r_[0,np.cumsum(inc)];Ef=lambda F:E[np.minimum(nF,np.ceil(np.sqrt(np.minimum(1,F))*nF-1e-12).astype(int))]
    Dn=max(Ef(np.array([1.]))[0],(q[1:]+Ef(we(q[:-1]))).max(),(X[1:]/n0+Ef(wl(X[:-1]))).max());ok.append(('C7 D',D-Dn))
    good=min(v for _,v in ok)>tiny
    if say: print('alpha %.3f lam %.3f D %.3f t %.4f l2 %.3f: a %.4f r0 %.4f omega %.4f C %.4f s %.4f c1 %.3f'%(al,lam,D,t,l2,a,r0,om,C,s,c1));[print('  %-20s margin %.5f'%v) for v in ok];print('ALL OK' if good else 'FAILS')
    return good if say else (good,ok)
if __name__=='__main__':
    v=[float(x) for x in sys.argv[1:]] or [.075,.17,1.7,.019,.24]
    sys.exit(0 if check(*v) else 1)
