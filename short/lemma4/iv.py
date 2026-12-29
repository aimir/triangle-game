# Minimal vectorized interval arithmetic with outward rounding (numpy float64).
# +,-,*,/,sqrt are IEEE correctly rounded; we widen every result by one ulp outward.
# exp, log, log1p: widened by 4 ulp (relative 2^-50) outward in addition.
import numpy as np
INF=np.inf
def dn(x): return np.nextafter(x,-INF)
def up(x): return np.nextafter(x,INF)
class I:
    __slots__=('lo','hi')
    def __init__(s,lo,hi=None):
        s.lo=np.asarray(lo,dtype=float); s.hi=np.asarray(lo if hi is None else hi,dtype=float)
    def __add__(a,b):
        b=_c(b); return I(dn(a.lo+b.lo),up(a.hi+b.hi))
    __radd__=__add__
    def __neg__(a): return I(-a.hi,-a.lo)
    def __sub__(a,b):
        b=_c(b); return I(dn(a.lo-b.hi),up(a.hi-b.lo))
    def __rsub__(a,b): return _c(b)-a
    def __mul__(a,b):
        b=_c(b)
        p=np.stack([a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi])
        p=np.where(np.isnan(p),0.0,p)
        return I(dn(p.min(0)),up(p.max(0)))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=_c(b)
        bad=(b.lo<=0)&(b.hi>=0)
        with np.errstate(all='ignore'):
            r=a*I(dn(1/b.hi),up(1/b.lo))
        return I(np.where(bad,-INF,r.lo),np.where(bad,INF,r.hi))
    def __rtruediv__(a,b): return _c(b)/a
    def sq(a):
        lo=np.where((a.lo<=0)&(a.hi>=0),0.0,np.minimum(a.lo*a.lo,a.hi*a.hi))
        return I(dn(lo),up(np.maximum(a.lo*a.lo,a.hi*a.hi)))
def _c(b): return b if isinstance(b,I) else I(b,b)
REL=2.0**-50
def isqrt(a): return I(dn(np.sqrt(np.maximum(a.lo,0))),up(np.sqrt(np.maximum(a.hi,0))))
def iexp(a):
    lo=np.exp(a.lo); hi=np.exp(a.hi)
    return I(dn(lo*(1-REL)),up(hi*(1+REL)))
def ilog(a):
    with np.errstate(all='ignore'):
        lo=np.where(a.lo>0,np.log(a.lo),-INF); hi=np.log(a.hi)
    return I(dn(lo-np.abs(lo)*REL-1e-300),up(hi+np.abs(hi)*REL+1e-300))
def imin(a,b): return I(np.minimum(a.lo,b.lo),np.minimum(a.hi,b.hi))
def imax(a,b): return I(np.maximum(a.lo,b.lo),np.maximum(a.hi,b.hi))
def pos(a): return I(np.maximum(a.lo,0),np.maximum(a.hi,0))
