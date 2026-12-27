# Explicit Maker plan in the "excess model" (transfer/obstacle.tex).  Types: B bulk; I,J (mass mI each); R^I_0,R^J_0 (mass m0 each, full level p0);
# Stage 1 never closes the last (designated) pairs (W is kept >= floor) and gets no threats from them.
# R^I_k,R^J_k k=1..L (mass mk each, level about 1-t_k).  Stage 1: all R raised on B in parallel.  Stage 2: I on R^I, J on R^J, th=1 always.
import numpy as np,sys
class G:
    def __init__(s,beta,m): K=len(m);s.b=beta;s.m=np.array(m,float);s.d=np.zeros((K,K));s.W=np.ones((K,K));s.F=np.ones((K,K));s.smax=0;s.why='';s.stage=1;s.floor=1e-4
    def T(s,a,b,X): return (s.m*s.d[a]*X[:,b]).sum()
    def S(s,a,b,X): return s.T(a,b,X)+s.T(b,a,X)
    def play(s,i,j,dt,cap=None):   # i gains level dt on partners j
        dd=dt/s.m[j];FF=np.where(s.W>(1.01*s.floor if s.stage==1 else .5*s.floor),s.F,0);S=s.S(i,j,FF);th=1.
        if S>1: th=1/S            # Maker can always choose partners with fewer threats
        s.smax=max(s.smax,th*S);fr=s.b*(1-th*S)*dd
        if s.W[i,j]<=2*s.floor or s.W[i,j]<fr: s.why='pair (%d,%d) exhausted'%(i,j);return False
        H=np.zeros_like(s.W)
        for A,B in((j,i),(i,j)): f=s.b*th*s.m[B]*s.d[B]*FF[A]*dd;H[A]+=f;H[:,A]+=f
        s.W=np.where(s.W>s.floor,np.maximum(s.floor,s.W-H),s.W);w=s.W[i,j]
        if w<=fr: s.why='pair (%d,%d) exhausted'%(i,j);return False
        s.W[i,j]=s.W[j,i]=w-fr;s.F[i,j]*=1-fr/w;s.F[j,i]=s.F[i,j];s.d[i,j]+=dd;s.d[j,i]=s.d[i,j];return True
def run(beta,x,m0,mk,mI,L=8,h=1e-3,out=False,pfrac=.985):
    m=[0,mI,mI]+([m0]+[mk/L]*L)*2;m[0]=1-sum(m);g=G(beta,m)
    p0=(1-np.sqrt(max(0,1-2/beta)))*pfrac;t0=1-p0;lev=[p0]+[max(0,1-(t0+(k+1)*(x-t0)/L)) for k in range(L)]
    R=[3+k for k in range(L+1)]+[4+L+k for k in range(L+1)];goal=lev+lev;x0=np.zeros(len(R));ok=True
    n=int(p0/h)
    for step in range(n):
        for a,r in enumerate(R):
            if x0[a]<goal[a]:
                if g.play(r,0,h): x0[a]+=h
                else: goal[a]=x0[a]
    if out: print(' R levels',x0.round(3)[:L+1],'W_RB',g.W[3:4+L,0].round(3),'W_R0R0 %.3f W_BB %.3f'%(g.W[3,3],g.W[0,0]),g.why)
    xs=0;sched=[(0,t0)]+[(k+1,(x-t0)/L) for k in range(L)]
    for k,l in sched:
        nn=max(1,int(np.ceil(l/h)))
        for _ in range(nn):
            for a,base in((1,3),(2,4+L)):
                if not g.play(a,base+k,l/nn): ok=False;break
            if not ok: break
        if not ok: break
    r=dict(beta=beta,ok=ok,xI=round((g.m*g.d[1]).sum(),3),S_typical=round(g.S(1,2,g.W),4),W_IJ=round(g.W[1,2],3),W_IB=round(g.W[1,0],3),W_IR0=round(g.W[1,3],3),W_JR0=round(g.W[2,3],3),smax=round(g.smax,3))
    return {k:(float(v) if not isinstance(v,(bool,)) else v) for k,v in r.items()},g.why
if __name__=='__main__':
    for beta in(2.02,2.05,2.1,2.15):
        for m0 in((beta-2)*.7,(beta-2)*1.,(beta-2)*1.5):
            print('m0 %.3f'%m0,*run(beta,.56,m0,.02,.0005,out=m0>(beta-2)*1.2))
