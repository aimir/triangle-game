#!/usr/bin/env python3
"""Independent cross-check of the interval certificate: re-verify a random sample of the
certified boxes with mpmath.iv (inf-sup interval arithmetic with directed rounding, its own
rigorous log), using formulas typed again from the text (not imported from ia_A/ia_B2).
Usage: python3 ia_mpmath_crosscheck.py [n_per_job]"""
import sys, random, numpy as np
from mpmath import iv, mpf
import ia_A, ia_B2
iv.prec=80
n=int(sys.argv[1]) if len(sys.argv)>1 else 400
def X(a,b): return iv.mpf([a,b])
C34=iv.mpf(3)/4; C43=iv.mpf(4)/3
def lo(x): return iv.mpf(x.a)
def hi(x): return iv.mpf(x.b)
def pos(x): return iv.mpf([max(x.a,0),max(x.b,0)])
def sq(x):
    if x.a<=0<=x.b: m=max(-x.a,x.b); return iv.mpf([0,(iv.mpf(m)*iv.mpf(m)).b])
    return x*x
def F(t,s,th,y,regime):
    D=1-t
    if regime==1:
        K2=1+t/4; K=iv.sqrt(K2); ka=t/4; z=C34*s*t
        num=(1-y)*D; den=3*s*(K+1)
        gain=(iv.mpf(max(num.a,0))/hi(den)).a           # lower bound of (1-y)kD/z = (1-y)D/(3s(K+1))
    else:
        K2=iv.mpf(1); K=iv.mpf(1); ka=iv.mpf(0)
        zlo=min((C34*lo(t)).a,(1-hi(t)).a); zhi=min((C34*hi(t)).b,(1-lo(t)).b)
        z=s*iv.mpf([zlo,zhi]); gain=0
    R=iv.sqrt(pos(sq(D)-sq(th*z)))
    nuh=t+(K2*sq(th)-ka)*z/2+y*(D-z*(1+th)/2)
    rat=z/(D+R); rat=iv.mpf([max(rat.a,0),min(rat.b,s.b)])
    val=sq(nuh)+C43*z*nuh*sq(nuh)-(1-y)*K*sq(th)*rat-ka/2+K2*sq(th)/2-y*(1+th)/2+gain
    return val.a
def lam2_lo(g):   # rigorous lower bound of -log(1-g)-g at the point g>=0
    G=iv.mpf(g)
    if g<0.02: v=sum(G**r/r for r in range(2,7))      # partial series, lower bound
    else: v=-iv.log(1-G)-G
    return v.a
def MAC(t,sz,q,regime):
    D=1-t
    if regime==1: K2=1+t/4; K=iv.sqrt(K2); ka=t/4; k=ka/(K+1)
    else: K2=iv.mpf(1); K=iv.mpf(1); ka=iv.mpf(0); k=iv.mpf(0)
    z=C34*t+sz*(D-C34*t)
    z=iv.mpf([max(z.a,(C34*lo(t)).a),min(z.b,(1-lo(t)).b)])
    Q=z*q; R=iv.sqrt(pos(sq(D)-sq(Q))); rho=K*R
    Om=D-z*(1+q)/2; de=D-z
    g=2*z*t+K2*sq(Q)-ka*sq(z); A=1-g
    L2=lam2_lo(max(g.a,0))
    P1=ka*z*de-sq(k)*z*D; P2=K*sq(Q)*(K-2*z/(D+R))
    U1=pos(2*z*rho-2*z*Om/A).b if A.a>0 else iv.mpf('inf').b
    U2=pos(t*t*(rho/Om-1/A)).b if (Om.a>0 and A.a>0) else iv.mpf('inf').b
    res=iv.mpf(L2)+(P1+P2)-iv.mpf(min(U1,U2))
    return res.a
random.seed(7); bad=0; tot=0
for name,run,f,args in [('A',ia_A.run,F,(0.0,0.33334,1)),('A',ia_A.run,F,(0.33333,1.0,2)),
                        ('B',ia_B2.run,MAC,(1e-4,1e-3,1)),('B',ia_B2.run,MAC,(1e-3,0.05,1)),
                        ('B',ia_B2.run,MAC,(0.05,0.33334,1)),('B',ia_B2.run,MAC,(0.33333,0.5715,2))]:
    mod=ia_A if name=='A' else ia_B2
    mod.CERT.clear(); ok,done,_=run(*args,collect=True); C=np.concatenate(mod.CERT)
    idx=random.sample(range(len(C)),min(n,len(C))); nb=0
    for i in idx:
        b=C[i]; ivs=[X(b[2*d],b[2*d+1]) for d in range(len(b)//2)]
        if not f(*ivs,args[2])>0: nb+=1
    bad+=nb; tot+=len(idx)
    print("%s t in [%g,%g]: %d of %d sampled certified boxes re-verified with mpmath.iv"%(name,args[0],args[1],len(idx)-nb,len(idx)))
print("cross-check:", "all sampled boxes re-verified" if bad==0 else "%d boxes NOT re-verified"%bad, "(%d boxes)"%tot)

# ---- full mode: re-verify EVERY certified box (multiprocessing) -------------------
def _chk(args):
    name,reg,boxes=args
    f=F if name=='A' else MAC
    return sum(1 for b in boxes if not f(*[X(b[2*d],b[2*d+1]) for d in range(len(b)//2)],reg)>0)
if __name__=='__main__' and len(sys.argv)>2 and sys.argv[2]=='full':
    import multiprocessing as mp_, time
    t0=time.time(); tasks=[]
    for name,run,args in [('A',ia_A.run,(0.0,0.33334,1)),('A',ia_A.run,(0.33333,1.0,2)),
                          ('B',ia_B2.run,(1e-4,1e-3,1)),('B',ia_B2.run,(1e-3,0.05,1)),
                          ('B',ia_B2.run,(0.05,0.33334,1)),('B',ia_B2.run,(0.33333,0.5715,2))]:
        mod=ia_A if name=='A' else ia_B2
        mod.CERT.clear(); ok,done,_=run(*args,collect=True); C=np.concatenate(mod.CERT)
        assert ok and len(C)==done
        # coverage: the certified leaves come from bisection; their volumes must add up to the whole box
        vol=np.prod(C[:,1::2]-C[:,0::2],axis=1).sum(); full=(args[1]-args[0])
        assert abs(vol-full)<=1e-12*full, (vol,full)
        for j in range(0,len(C),2000): tasks.append((name,args[2],C[j:j+2000]))
    with mp_.Pool() as pool: nbad=sum(pool.map(_chk,tasks))
    ntot=sum(len(x[2]) for x in tasks)
    print("FULL mpmath.iv re-verification: %d boxes, %d not re-verified, %.0fs"%(ntot,nbad,time.time()-t0))
