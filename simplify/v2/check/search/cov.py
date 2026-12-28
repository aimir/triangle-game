import numpy as np,ctypes,sys,time,json,os
from scipy.optimize import linprog
D=ctypes.c_double;dp=ctypes.POINTER(D);P=lambda a:a.ctypes.data_as(dp)
lib=ctypes.CDLL(os.path.dirname(os.path.abspath(__file__))+'/liborc.so');lib.init.argtypes=[D]*2;lib.setz.argtypes=[D]*3;lib.oracle.argtypes=[dp,dp,ctypes.c_int,ctypes.c_int]
lam=float(os.environ.get('LAM','.5'));NP=7;W=10+2*NP;cg=(lam/3)**.5
h=lambda t:lam*t*(1-t)
MODE=os.environ.get('MODE','soft')
def kap(tau,tp):
    if MODE!='soft':
        v=(np.log((1-tau)/tau)+np.log((1-tp)/tp))/(2*lam);return (1-np.exp(-2*v))/(2*v)
    f=lambda t:(.5-t/3)/(1-t)**2+np.log((1-t)/t)
    v=(f(tau)+f(tp))/(2*lam);return (1-np.exp(-2*v))/(2*v)
def phi(x,tau,tp): # Phi(x)= x + phi.z
    x=np.asarray(x,float);H=lam*(x*x/2-x**3/3);J=(tp**3-np.maximum(tp-cg*x,0)**3)/(3*cg*tp)
    if MODE!='soft':J=tau*x+(tp**2-np.maximum(tp-cg*x,0)**2)/cg
    return np.stack([-2*H,0*x,-2*x+x*x+2*H,0*x,0*x,2*x-cg*x*x,tau*x+J],-1)
POOL=[] # list of (rowcoef[14] with om entries = -uT^2/2, const)
def cond():
    A=[];B=[]
    for o in (1,1+NP):
        for co,b in (((2*lam,2,-2-2*lam,0,0,2*cg,2*cg),0),((0,0,0,2,1,0,0),1),((-1,0,1,0,0,0,0),0),((0,1,-1,1,0,cg,cg),0)):
            r=np.zeros(2*NP+2);r[o:o+NP]=co;A.append(r);B.append(b)
    return A,B
def ora(z,k,m=60,fine=0):
    lib.init(k,lam);buf=np.zeros(W*m);n=lib.oracle(P(np.ascontiguousarray(z).copy()),P(buf),m,fine);return buf[:W*n].reshape(n,W)
def solve(Q,tau,tp,tmax=5,tol=1e-3,big=80,pool=None,wt=None):
    """min over z of max over Q of y0+Phi_a(x)+Phi_b(y)+need-1 ; returns value, lower bound, z=(y0,14)"""
    Q=np.asarray(Q,float);k=kap(tau,tp);A,B=cond();need=np.maximum(h(Q[:,0]),h(Q[:,1]))
    pa,pb=phi(Q[:,0],tau,tp),phi(Q[:,1],tau,tp)
    ww=wgt(Q);A+=[np.r_[1,a,b,-w_] for a,b,w_ in zip(pa,pb,ww)];B+=list(1-need-Q.sum(1));A=np.array(A);B=np.array(B)
    pool=POOL if pool is None else pool
    def rows(R):
        X=np.array(R)[:,9:];M=np.zeros((len(X),2*NP+2));M[:,0]=-1;M[:,1:1+2*NP]=X[:,1:];return M,-X[:,0]
    act=list(range(min(len(pool),0)));A2=np.zeros((0,2*NP+2));B2=np.zeros(0);c=np.zeros(2*NP+2);c[-1]=1
    bd=[(0,None)]+[(0,big)]*(2*NP)+[(None,None)];bd[7]=(0,0);bd[14]=(0,0);best=1e9;Y=None;t0=time.time();lb=-9
    if len(pool):PA,PB=rows(pool)
    else:PA,PB=A2,B2
    for it in range(400):
        while True: # LP over working set, adding violated pool rows
            r=linprog(c,A_ub=np.vstack([A,A2]),b_ub=np.r_[B,B2],bounds=bd,method='highs')
            if r.x is None:print("lp fail",r.message);return best,lb,Y,k
            if not len(PA):break
            v=PA@r.x-PB;i=np.argsort(-v)[:40];i=i[v[i]>1e-7]
            if not len(i):break
            A2=np.vstack([A2,PA[i]]);B2=np.r_[B2,PB[i]]
            if len(A2)>700:
                s=B2-A2@r.x;j=np.argsort(s)[:350];A2,B2=A2[j],B2[j]
        lb=r.fun;l=.4 if it%3 else 1;z=r.x if Y is None else l*r.x+(1-l)*Y
        R=ora(z[1:1+2*NP],k);ub=max(0,R[0,0]) if len(R) else 99
        T=((ub+pa@z[1:1+NP]+pb@z[1+NP:1+2*NP]+need+Q.sum(1)-1)/ww).max()
        if T<best:best=T;Y=z.copy();Y[0]=ub
        if best-lb<tol or time.time()-t0>tmax:break
        new=[q for q in R if q[0]>z[0]+1e-9 or it==0]
        if len(new):
            M,b=rows(new);A2=np.vstack([A2,M]);B2=np.r_[B2,b];PA=np.vstack([PA,M]);PB=np.r_[PB,b];pool.extend(new)
    return best,lb,Y,k
def wgt(Q):return np.minimum(1,4*np.maximum(1-Q[:,0],Q[:,1]))
def slack(Y,tau,tp,Q):
    Q=np.asarray(Q,float);return (1-np.maximum(h(Q[:,0]),h(Q[:,1]))-(Y[0]+phi(Q[:,0],tau,tp)@Y[1:1+NP]+phi(Q[:,1],tau,tp)@Y[1+NP:1+2*NP]+Q.sum(1)))/wgt(Q)
if __name__=='__main__':
    x,y=eval(sys.argv[1]);C=float(sys.argv[2]);best=None
    for za in (.03,.06,.1,.15,.2,.3):
        for zb in (.05,.1,.2,.4):
            lib.setz(za,zb,C);r=solve([(x,y)],.1,.1,tmax=3,pool=[]);nd=max(h(x),h(y));v=(-r[0]*wgt(np.array([[x,y]]))[0])/nd+1
            if best is None or v>best[0]:best=(v,za,zb,np.round(r[2],2).tolist())
    print(lam,(x,y),"C",C,"ratio %.2f"%best[0],best[1:],flush=True)
