# Exact/grid check of the inequalities (i)-(vi) of rulen.tex in the limit r=r0, eps'=0, and of the polynomial in the proof of (vi).
from fractions import Fraction as Q
def f(b,r):K=3-Q(7,8)*b;return Q(5,4)*r-K*r/(1-r)+(1-r)**2/(2*b)
ok=all(f(b,b/8)==(91*b**3-200*b**2-192*b+512)/(128*b*(8-b)) for b in [Q(2)+Q(i,20) for i in range(6)])
print("polynomial identity at 6 points (cross-multiplied degree 3):",ok)
mn=[9]*6
N=400
for i in range(N):
  b=Q(2)+Q(2,7)*i/N; z2=1-2/b; g=lambda x:b/2*((1-x)**2-z2)
  for j in range(1,200):
    t=Q(j,400)            # t=1-y in (sqrt2 zeta, 1/2)
    if t*t<=2*z2: continue
    y=1-t; r=b/2*t*t; c=1-r; G=g(y); xe=(c-b*r*y*y/c+2*r*G/c)/b
    v=[G-r/2, c-b/4-G, 1-y/c, 1-b*(xe*xe/c+r*y*y/c/c), g(r*y/c+xe)-r*G/c, 1-(r*y/c+xe)]
    mn=[min(p,q) for p,q in zip(mn,v)]
print("smallest margins on the grid (i),(iii),(iv),(v),(vi),z<1:",["%.4g"%float(x) for x in mn],"(i) and (iii) tend to 0 at the ends of the range of y: 1-y -> sqrt2 zeta, 1-y -> 1/2; (iv) tends to 0 for y -> 1")
