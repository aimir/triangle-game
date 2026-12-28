# Exact (rational) check of the side conditions (K1)-(K8) of small_heavy.tex. No floating point is used in the checks.
# usage: python3 constants.py          the two parameter sets of the paper
#        python3 constants.py scan     floating-point scan for the largest alpha (only for orientation)
import sys
from fractions import Fraction as Q
def conds(l,lam,t,sig,al,D,B=Q(201,100)):
    D0=1/(2*(1-3*lam)); K=al*D*D+l/(2*(t-l))+D0*t; r=1-B*K
    out=[('K1  l<lam<t<1-2lam, 3lam<1, 0<sig<1',min(lam-l,t-lam,1-2*lam-t,1-3*lam,sig,1-sig))]
    out.append(('K2  r=1-2.01K > 0',r))
    if r<=0: return out,{}
    de=D0*t/r+D0*al/t; a=2*sig*(1-de)
    out.append(('K3  delta<1, a=2 sig(1-delta) > 1',min(1-de,a-1)))
    if a<=1: return out,{}
    U=t*t+B*lam*(l+sig*(1-de)*t); mu=al+(B*l+U)/r
    out.append(('K4  late diverting is paid',r/B*(1-2*al-(B*lam+2*U)/r)-sig*(1-de)*t))
    s0=1-lam-l; Y=lam-l-al*D; g=2*s0*Y-mu
    out.append(('K5a 2 s0 Y > mu',g)); out.append(('K5b r(2 s0 Y-mu)^2 > 4 s0 alpha',r*g*g-4*s0*al))
    out.append(('K6  (1-sig)(1-delta)t <= min(t-lam,1-3lam)',min(t-lam,1-3*lam)-(1-sig)*(1-de)*t))
    D1=a/((a-1)*2*(1-sig)*(1-de)*t); out.append(('K7  D1 < D',D-D1))
    return out,dict(D0=D0,r=r,delta=de,a=a,Ustar=U,mu=mu,D1=D1,alD=al*D)
def show(name,p,extra=False):
    out,v=conds(*p); print(name,' '.join('%s=%s'%(n,x) for n,x in zip(('l','lambda','t','sigma','alpha','D'),p)))
    if extra: out.append(('K8  alpha D < l (corollary)',p[0]-p[4]*p[5]))
    for n,x in out: print('   %-48s margin %.3e  %s'%(n,float(x),'ok' if x>0 else 'FAILS'))
    print('   '+' '.join('%s=%.4f'%(k,float(x)) for k,x in v.items())); print('   ALL OK' if all(x>0 for _,x in out) and len(out)>=8 else '   NOT ALL OK')
if __name__=='__main__':
    if sys.argv[1:]==['scan']:
        import itertools
        for cor in (False,True):
            best=None
            for li,la,ti,si in itertools.product((.001,.002,.003,.005,.0075,.01,.0125,.015,.02),[.03+.004*i for i in range(35)],[.05+.01*i for i in range(20)],(.6,.65,.7,.75,.8,.85,.9)):
                if not cor and li!=.01: continue
                lo,hi=0.,1e-2
                def ok(al):
                    D=20.
                    for _ in range(60):
                        out,v=conds(li,la,ti,si,al,D,2.01)
                        if not v or min(x for n,x in out[:-1])<=0: return False
                        if v['D1']<D*.9999: return (not cor) or al*D<li
                        D=v['D1']*1.001
                    return False
                if not ok(0): continue
                for _ in range(25):
                    mi=(lo+hi)/2
                    if ok(mi): lo=mi
                    else: hi=mi
                if best is None or lo>best[0]: best=(lo,li,la,ti,si)
            print('corollary' if cor else 'theorem, l=.01','largest alpha about',best)
    else:
        show('Theorem:',(Q(1,100),Q(8,100),Q(1,10),Q(4,5),Q(1,10**5),Q(120)),True)
