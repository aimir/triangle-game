# Rigorous check of the certificate (rho_i,e_i), i=0..24, nodes M_i = 33 i/800 (X=0.99), both piecewise linear.
#   g=e-M, 1/beta0=int_0^X g (exact rational), w=1-beta0*int_0^M g, r=rho*w, N=exp(-beta0*int_0^M rho)
#   (A) N(b)e(a)+N(a)r(b) <= 1-eta     (B) N(a)(b+r(b))+N(b)(a+r(a)) <= 1-eta    for ALL a,b in [0,X]
# On each fine cell upper bounds are used for every factor (N, w decreasing; e, rho linear on the cell).
# Exact rationals up to the final conversion; floats afterwards carry relative error < 1e-14, absorbed by TOL.
from fractions import Fraction as F
import numpy as np, sys, os, math
S=int(sys.argv[1]) if len(sys.argv)>1 else 800; TOL=1e-9
rows=[l.split() for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cert.txt'))]
rho=[F(r[1]) for r in rows]; e=[F(r[2]) for r in rows]; m=len(rows)-1; assert m==24
H=F(33,800); X=m*H; assert X==F(99,100); assert min(rho)>=0
node=[i*H for i in range(m+1)]; assert all(e[i]>node[i] for i in range(m+1))      # g>0, so w is decreasing
h=H/S; Ms=[];E=[];R=[];Ig=[];Ir=[]; ig=F(0);ir=F(0)
for i in range(m):
    for j in range(S+(i==m-1)):
        t=F(j,S); M=node[i]+j*h; ev=e[i]+t*(e[i+1]-e[i]); rv=rho[i]+t*(rho[i+1]-rho[i])
        if Ms: ig+=h*((E[-1]-Ms[-1])+(ev-M))/2; ir+=h*(R[-1]+rv)/2                  # exact: integrands linear on the cell
        Ms.append(M);E.append(ev);R.append(rv);Ig.append(ig);Ir.append(ir)
beta=1/ig; print('beta0 = %s = %.8f   sqrt(beta0) = %.8f'%(beta,float(beta),math.sqrt(beta)))
assert beta<F(1462,1000)**2; print('beta0 < 1.462^2 = 2.137444: OK')
w=[1-beta*x for x in Ig]; assert w[-1]==0 and all(w[k]>=w[k+1] for k in range(len(w)-1))
up=lambda x: float(x)*(1+1e-14)+1e-300; n=len(Ms)-1
eU=np.array([up(max(E[k],E[k+1])) for k in range(n)]); rU=np.array([up(max(R[k],R[k+1])*w[k]) for k in range(n)])
MU=np.array([up(Ms[k+1]) for k in range(n)]); NU=np.array([math.exp(-float(beta*Ir[k]))*(1+1e-13) for k in range(n)])
ma=mb=0
for k in range(0,n,400):
    a=slice(k,k+400)
    ma=max(ma,(np.outer(eU[a],NU)+np.outer(NU[a],rU)).max()); q=MU+rU; mb=max(mb,(np.outer(NU[a],q)+np.outer(q[a],NU)).max())
print('cells',n,' sup A <= %.7f   sup B <= %.7f'%(ma+TOL,mb+TOL)); assert ma+TOL<1 and mb+TOL<1; print('CERTIFICATE VALID')
