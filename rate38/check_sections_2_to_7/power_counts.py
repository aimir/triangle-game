# All power counts of Sections 2-7 (and the ones of Section 8 that use the same budget). Written by an AI agent.
# kappa = L^K n^(-1/8), q ~ n^(1/2), M = n^(-m), 0<=m<=1/16 (M between 1 and sqrt(kappa)).  A term n^a kappa^b M^c L^d.
# Requirement lhs <= rhs: exponent of n must be <0, or =0 and then the exponent of L must be negative for K large.
from fractions import Fraction as Fr
def T(n=0,k=0,M=0,L=0,q=0): return (Fr(n)+Fr(q)/2,Fr(k),Fr(M),Fr(L))
half=Fr(1,2)
req={
 'count (a): sqrt(L^2 q n) <= k^2 n':(T(n=half,q=half,L=1),T(n=1,k=2)),
 'lev: k^-1/2 L^2 q/n <= k^3':(T(k=-half,L=2,q=1,n=-1),T(k=3)),
 'load: Gamma <= ell':(T(k=-2,L=11),T(k=2,q=1,L=-10)),
 'load: alpha^3 q <= ell':(T(k=3,L=-3,q=1),T(k=2,q=1,L=-10)),
 'fast: 1 <= theta_p q':(T(),T(k=Fr(1,4),M=half,q=1)),
 'pay (c1): k^-1 L^2/q <= y':(T(k=-1,L=2,q=-1),T(M=1)),
 'pay, pair term 1: k^-3 L^4 q n <= k n^2':(T(k=-3,L=4,q=1,n=1),T(k=1,n=2)),
 'pay, pair term 2 (loads): k L^-10 q^2 n <= k n^2':(T(k=1,L=-10,q=2,n=1),T(k=1,n=2)),
 'pay, pair term 3: k^-2 L^2 n q <= k n^2':(T(k=-2,L=2,q=1,n=1),T(k=1,n=2)),
 'pay, pair term 4: k^-3 n q <= k n^2':(T(k=-3,q=1,n=1),T(k=1,n=2)),
 'pay, use of k <= y':(T(k=1),T(M=1)),
 'pay, same turn: k^-1 q/n <= k':(T(k=-1,q=1,n=-1),T(k=1)),
 'pay (c4): k^-1/2 L^2/q <= y':(T(k=-half,L=2,q=-1),T(M=1)),
 'most: (t3) L^2 q/sqrt k <= few':(T(k=-half,L=2,q=1),T(k=3,n=1,L=-5)),
 'most: (t5),(t6) L^2 q/k <= few':(T(k=-1,L=2,q=1),T(k=3,n=1,L=-5)),
 'exc (a): L^7 q/k <= few':(T(k=-1,L=7,q=1),T(k=3,n=1,L=-5)),
 'exc (b): k^-1/2 L^2 n <= k n q':(T(k=-half,L=2,n=1),T(k=1,n=1,q=1)),
 'exc (b): sqrt(k) L^-1/2 <= sqrt(k)':(T(k=half,L=-half),T(k=half)),
 'trans: k <= w^2 is k<=k (constants 1/100 against 1/32)':(T(),T()),
 'list: few*n <= k nu_p n^2/L':(T(k=3,n=2,L=-5),T(k=Fr(5,2),M=1,n=2,L=-2)),
 'cdyn: few <= k M n/L':(T(k=3,n=1,L=-5),T(k=1,M=1,n=1,L=-1)),
 'cdyn: L^2 q <= k^2 n':(T(L=2,q=1),T(k=2,n=1)),
 'cdyn: sqrt(k) q <= w q is an equality of orders (constant c_3)':(T(k=half),T(k=half)),
 'S8 mflag: q k^-2 L^5 <= k^2 n/L^4':(T(q=1,k=-2,L=5),T(k=2,n=1,L=-4)),
 'S8 mflag loads: k^2 n/L^10 <= k^2 n/L^4':(T(k=2,n=1,L=-10),T(k=2,n=1,L=-4)),
 'S8 list: k^2 n^2/L^4 <= k nu_m n^2/L':(T(k=2,n=2,L=-4),T(k=2,n=2,L=-2)),
 'S8 last: L^14 k^-3 q <= k n':(T(L=14,k=-3,q=1),T(k=1,n=1)),
}
for name,(l,r) in req.items():
    out=[]
    for m in (Fr(0),Fr(1,16)):
        d=[a-b for a,b in zip(l,r)]
        # M = n^-m; at m=1/16 M ~ sqrt(kappa) = L^(K/2) n^(-1/16)
        en=d[0]-d[1]/8-d[2]*m; K=d[1]+(d[2]/2 if m else 0); eL=d[3]
        ok= en<0 or (en==0 and (K<0 or (K==0 and eL<0)))
        out.append('%s n^%s L^(%sK%+g)'%('ok ' if ok else ('tie' if en==0 and K==0 and eL==0 else 'FAIL'),en,K,float(eL)))
    print('%-62s M=1: %-26s M=sqrt k: %s'%(name,out[0],out[1]))
