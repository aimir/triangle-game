# As attack2, but R^I is built first and R^J afterwards, with different masses (hand estimate: m_J0 >= beta-2, m_I0 >= 3(beta-2)).
from attack2 import G
import numpy as np,sys
def run(beta,x,mI0,mJ0,mk,mI,L=6,h=1e-3,out=False,margin=.01):
    m=[0,mI,mI]+[mI0]+[mk/L]*L+[mJ0]+[mk/L]*L;m[0]=1-sum(m);g=G(beta,m);t0s=[];levs=[]
    for base in(3,4+L):
        R=[base+k for k in range(L+1)];x0=np.zeros(L+1);goal=np.full(L+1,9.)
        # first pass: all together until exhaustion of the first type; later types stop at 1-t
        p0=None;act=[True]*(L+1)
        tgt=None
        # estimate of the final level p0 from the capacity, refined by bisection below
        from copy import deepcopy
        lo,hi=.3,.99;save=deepcopy(g)
        for it in range(12):
            p=(lo+hi)/2;g=deepcopy(save);t0=1-p;tt=max(0,x-t0);lev=[p]+[min(p,1.001-(t0+k*tt/L)) for k in range(L)];x0=np.zeros(L+1);good=True;hh=4*h
            while good and min(a-b for a,b in zip(x0,lev))<-1e-9:
                for a,r in enumerate(R):
                    if x0[a]<lev[a]-1e-9:
                        s=min(hh,lev[a]-x0[a])
                        if not g.play(r,0,s): good=False;break
                        x0[a]+=s
            if good: lo=p
            else: hi=p
        p=lo-margin;g=deepcopy(save);t0=1-p;tt=max(0,x-t0);lev=[p]+[min(p,1.001-(t0+k*tt/L)) for k in range(L)];x0=np.zeros(L+1)
        while min(a-b for a,b in zip(x0,lev))<-1e-9:
            for a,r in enumerate(R):
                if x0[a]<lev[a]-1e-9:
                    s=min(h,lev[a]-x0[a]);g.play(r,0,s);x0[a]+=s
        t0s.append(t0);levs.append(np.round(lev,3))
    g.stage=2;res=[]
    for a,base,t0 in((1,3,t0s[0]),(2,4+L,t0s[1])):
        ok=True
        for k,l in [(0,t0)]+[(k+1,max(0,x-t0)/L) for k in range(L)]:
            nn=max(1,int(np.ceil(l/h)))
            for _ in range(nn):
                if not g.play(a,base+k,l/nn): ok=False;break
            if not ok: break
        res.append(ok)
    xl=lambda i:(g.m*g.d[i]).sum()
    print('beta %.3f mI0 %.3f mJ0 %.3f p_I %.3f p_J %.3f | x_I %.3f x_J %.3f ok %s | typical pair (I,J): S %.4f W %.3f | W_IB %.3f W_JB %.3f W_IR0 %.3f W_JR0 %.3f W(I,RJ) %.3f W(J,RI) %.3f max play threat %.4f %s'%(beta,mI0,mJ0,1-t0s[0],1-t0s[1],xl(1),xl(2),res,g.S(1,2,g.W),g.W[1,2],g.W[1,0],g.W[2,0],g.W[1,3],g.W[2,4+L],g.W[1,4+L],g.W[2,3],g.smax,g.why),flush=True)
    return g
if __name__=='__main__':
    for beta,x,a,b in((2.01,.56,.06,.02),(2.02,.56,.1,.035),(2.05,.55,.2,.07)): run(beta,x,a,b,.01,.0002,h=2e-3)
