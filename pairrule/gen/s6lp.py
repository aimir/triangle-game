import numpy as np,ctypes,sys,time
from scipy.optimize import linprog
lib=ctypes.CDLL('./liborc6.so')  # g++ -O2 -shared -fPIC -o liborc6.so orc6.cpp
D=ctypes.c_double;dp=ctypes.POINTER(D)
lib.init.argtypes=[ctypes.c_int,D,D,dp,ctypes.c_int,dp];lib.oracle.argtypes=[dp,dp,ctypes.c_int,D];lib.setops.argtypes=[ctypes.c_int,ctypes.c_int,dp]
P=lambda a:a.ctypes.data_as(dp)
def K2of(r1):return r1*(1-np.exp(-1/r1))/2
class Eta:
  def __init__(s,kn):s.kn=kn;s.e=np.array([0]+[k[0] for k in kn]);s.v=np.array([0]+[k[1] for k in kn]);s.top=s.v[-1]
  def __call__(s,e):return np.interp(e,s.e,s.v)
  def nu(s,r1):
    y=np.unique(np.concatenate([[v for v in s.v if v<r1],[r1]]));ei=np.interp(y,s.v,s.e);return float(((ei[1:]+ei[:-1])*np.diff(y)).sum()/r1)
UG=np.unique(np.round(np.concatenate([np.arange(0,1.,.1),np.arange(1.,2.5,.15),np.arange(2.5,6.1,.5)]),6))
class LP:
  def __init__(s,eta,ph,big=300,ug=None):
    s.eta=eta;s.ph=np.array(list(ph)+[0.]);s.m=m=len(s.ph);s.big=big
    s.ug=np.unique(np.concatenate([UG if ug is None else ug,-np.log(s.ph[:-1])]));s.M=4+3*m-1;s.N=1+2*s.M+5;s.maxr=500;s.buf=np.zeros(s.maxr*(2+2*s.M))
  def pts(s,x):
    L=[(0,0,1.),(x,0,1.),(x,x,1-x)];rec=[(0,0)]
    if x>=1-1e-12:L=L[:2];rec+=[(1,1),(1,0)]
    T=sorted(set([t for e in s.eta.e[1:] for t in (e,1-e) if t<x-1e-12 and min(t,1-t)>=e-1e-12]+[x]))
    for t in T:
      r=float(s.eta(min(t,1-t)))
      if r>1e-12:L+=[(t,0,r),(t,t,r)]
    return L,rec
  def set(s,hi,r1):
    s.r1=r1;s.nu=s.eta.nu(r1);s.K2=K2of(r1);lib.init(s.m,s.nu,s.K2,P(s.ph),len(s.ug),P(s.ug));s.R=[]
    for sd in (0,1):
      L,rec=s.pts(hi[sd]);s.R.append(rec);a=np.ascontiguousarray(np.array(L,float).ravel());lib.setops(sd,len(L),P(a))
  def oracle(s,y,cutoff,k=40):
    z=np.ascontiguousarray(y[1:1+2*s.M]);n=lib.oracle(P(z),P(s.buf),k,cutoff);return s.buf[:n*(2+2*s.M)].reshape(n,-1).copy()
  def xs(s,lo,hi,side):
    X=set([lo,hi,(lo+hi)/2]);
    for e in s.eta.e[1:]:
      t=1-e if side==0 else e
      if lo<t<hi:X.add(t)
    return sorted(X)
  def dense(s,lo,hi,side):return np.unique(np.concatenate([np.linspace(lo,hi,33),s.xs(lo,hi,side)]))
  def total(s,y,lo,hi,ub):
    E=[]
    for sd in (0,1):
      x=s.dense(lo[sd],hi[sd],sd);Y=y[1+s.M*sd]*x+y[2+s.M*sd]*x*x/2;E+=[Y.max(),(Y+s.eta(1-x if sd==0 else x)).max()]
    return ub+max(E[0]+E[3],E[1]+E[2])
  def base(s,lo,hi):
    A=[];b=[];m=s.m;iE=1+2*s.M
    for sd in (0,1):
      off=1+s.M*sd
      for t,A_ in s.R[sd]:
        for j in range(m):
          for g in ([s.ph[j]] if j<m-1 else [])+[s.ph[j-1] if j else 1.]:
            r=np.zeros(s.N);r[off]=-1;r[off+1]=-t;r[off+2]=2*(t-A_);r[off+3]=2*s.nu;r[off+4+j]=-2*(1-A_);r[off+4+m+j]=2
            if j<m-1:r[off+4+2*m+j]=-np.log(g)
            A.append(r);b.append(-g-1e-4)
      for x in s.xs(lo[sd],hi[sd],sd):
        for w in (0,1):
          r=np.zeros(s.N);r[off]=x;r[off+1]=x*x/2;r[iE+2*sd+w]=-1;A.append(r);b.append(-w*float(s.eta(1-x if sd==0 else x)))
    for i,j in ((0,3),(1,2)):
      r=np.zeros(s.N);r[0]=1;r[iE+i]=1;r[iE+j]=1;r[iE+4]=-1;A.append(r);b.append(0)
    return A,b
  def solve(s,lo,hi,r1,full=0,tmax=20,tol=1e-3,maxit=400,verb=0,y0=None,stop=None):
    # minimises max over the box of (bound on S + need); certificate iff < 1
    s.set((1.,hi[1]) if full else hi,r1);t0=time.time();N=s.N;c=np.zeros(N);c[-1]=1;big=s.big
    bd=[(0,None)]+([(-big,big),(-big,big)]+[(0,big)]*(3*s.m+1))*2+[(None,None)]*5
    A0,b0=s.base(lo,hi);A=[];b=[]
    def lp():
      for me in ('highs','highs-ipm'):
        q=linprog(c,A_ub=np.array(A0+A),b_ub=np.array(b0+b),bounds=bd,method=me)
        if q.x is not None:return q
      return None
    q=lp()
    if q is None:return None
    y=q.x.copy() if y0 is None else y0.copy();best=1e9;lb=-1e9;Yb=y.copy();stage=0
    for it in range(maxit):
      cu=y[0]-.5*(1+abs(y[0])*.02) if it else -1e17;R=s.oracle(y,cu,500 if stage else 50);ub=max(R[0,0],0,cu);tot=s.total(y,lo,hi,ub)
      if tot<best:best=tot;Yb=y.copy();Yb[0]=ub
      if stop is not None and stage==0 and best<stop[0]:
        stage=1;ph1=-np.log(s.ph[:-1]);uf=np.unique(np.round(np.concatenate([np.arange(0,3.,.04),np.arange(3.,6.1,.4),ph1]),7));lib.init(s.m,s.nu,s.K2,P(s.ph),len(uf),P(uf));y=Yb.copy();best=1e9;y[0]=1e9;ii=0
        R=s.oracle(y,Yb[0]-.3*(1+Yb[0]*.01),500);ub=max(R[0,0],0);best=s.total(y,lo,hi,ub);Yb=y.copy();Yb[0]=ub;y[0]=Yb[0]-1e-7;tot=best
      if best-lb<tol or time.time()-t0>tmax:break
      if stop is not None and ((best<stop[0] and stage==1) or lb>stop[1]):break
      n=0
      for r in R[:120]:
        if r[0]<=y[0]+1e-9 and it>0:continue
        ro=np.zeros(N);ro[0]=-1;ro[1:1+2*s.M]=r[2:];A.append(ro);b.append(-r[1]);n+=1
      q=lp()
      if q is None:break
      lb=q.fun;lam=.35 if it%5 else 1;y=lam*q.x+(1-lam)*Yb
      if len(A)>1200:
        sl=np.array(b)-np.array(A)@q.x;kp=np.argsort(sl)[:700];A=[A[i] for i in kp];b=[b[i] for i in kp]
    s.y=Yb;s.lb=lb;s.it=it;s.best=best
    if verb:print(lo,hi,"r1 %.4f best %.5f lb %.5f it %d y0 %.3f %.1fs"%(r1,best,lb,it,Yb[0],time.time()-t0),flush=True)
    return best
ETA=Eta([(.04,.0144),(.1,.048),(.2,.08)])
if __name__=='__main__':
  L=LP(ETA,(.86,.67,.45,.25,.1),big=2000)
  for (x,rs) in (((.72,.7),(.08,)),((.75,.72),(.08,)),((1.,.1),(.02,.035)),((.95,.1),(.02,.035)),((.9,.2),(.035,.05)),((1.,.004),(.0004,.001)),((.9985,.004),(.0004,.001)),((.996,.004),(.001,.0015))):
    for r1 in rs:L.solve(x,x,r1,tmax=8,verb=1,tol=2e-3*max(x[1],1-x[0]))
