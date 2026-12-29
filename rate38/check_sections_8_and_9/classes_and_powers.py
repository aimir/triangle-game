# (1) class geometry: smallest sup-distance (in units of M) from C^(j) to the complement of C^(j+1);
# (2) constants of the conclusion; (3) powers of kappa, q, L in Sections 8, 9 and the K0 they need. Written by an AI agent.
import numpy as np
from fractions import Fraction as Fr
al=[j/5000 for j in range(6)]
def inC(j,w,y): return ((w<=(1+al[j])/100)&(y<=(1+al[j])/100))|((y<=.9*(1+al[j]))&(10*w<=(1+al[j])*y))
rng=np.random.default_rng(1)
# worst direction: for the box w+d or y+d; for the wedge (w+d,y-d) or y+d. Smallest d with the moved point outside C^(j+1), bisection over directions
dirs=[(1,-1),(1,0),(0,1),(1,1),(-1,1),(0,-1),(-1,0),(-1,-1)]
for j in range(5):
    best=(9,);
    P=[]
    a=1+al[j]
    y=np.r_[np.linspace(1e-6,.9*a,4000),np.linspace(.0099,.0102,2000)]
    P+= [(a*t/10*f,t) for t in y for f in (0,.5,.99,1)]           # wedge, also its boundary
    g=np.linspace(0,a/100,60); P+=[(u,v) for u in g for v in g]     # box
    P=np.array([p for p in P if max(p)>0]); w,yy=P[:,0],P[:,1]; ok=inC(j,w,yy); w,yy=w[ok],yy[ok]; M=np.maximum(w,yy)
    d=np.full(len(w),9.)
    for dx,dy in dirs+[tuple(rng.uniform(-1,1,2)) for _ in range(40)]:
        for e in np.geomspace(1e-7,.2,1200):
            out=~inC(j+1,np.maximum(w+dx*e*M,0),np.maximum(yy+dy*e*M,0)); d=np.where(out&(e<d),e,d)
    k=int(np.argmin(d)); print('C^(%d)->outside C^(%d): min distance/M ~ %.3e at (w,y)=(%.4g,%.4g)  text: 1e-6'%(j,j+1,d[k],w[k],yy[k]))
d0=1e-6; c6=1e-6; c7=min(c6,d0/300)/2
print('c7=min(c6,delta0/300)/2 = %.2e, needed |Y| >= %.2e kappa M n/L'%(c7,c7/50))
Cp=7/1e-5+1; Cpp=3+6+2*1.3*3*2.1+1  # clock sum per nu n: 3 (time) + 6 (levels) + closings 2*1.3*3*beta, +1 for the few further ones
print("C' = %.3g -> c_nu < %.2e;  C'' = %.3g -> c_nu < %.2e;  cdyn(A): c_nu <= %.2e"%(Cp,c7/50/Cp,Cpp,(c7/50/Cpp)**2,(.125e-4/3520)**2))
# powers: kappa = L^K n^(-1/8), q ~ n^(1/2). term = (n,kappa,q,L)
req={
 'F1: L^2 q <= k^2 n/L^4':((0,0,1,2),(1,2,0,-4)),
 'F2,F3: L q Lambda_m/n = k^-2 L^4 q <= k^2 n/L^4':((0,-2,1,4),(1,2,0,-4)),
 'F2 hits, F3: L q Theta_1 = k^-1 L^4 q':((0,-1,1,4),(1,2,0,-4)),
 'F2,F3 loads: ell q = k^2 q^2/L^10':((0,2,2,-10),(1,2,0,-4)),
 'mflag: Theta_1 <= k^-2':((0,-1,0,3),(0,-2,0,0)),
 'last (c),(d): L^14 k^-3 q <= k n':((0,-3,1,14),(1,1,0,0)),
 'last (b): L^2 q <= o(n)':((0,0,1,2),(1,0,0,-1)),
 'smooth: n L^2 k^-2 <= Lambda_m/L^0.5':((1,-2,0,2),(1,-2,0,2.5)),
 'list L0: k^2 n^2/L^4 <= k^2 n^2/L^2':((2,2,0,-4),(2,2,0,-2)),
 'list L1: L^2 q n <= k^2 n^2/L^3':((1,0,1,2),(2,2,0,-3)),
 'sthr(b): L^2 q <= k n/L^2':((0,0,1,2),(1,1,0,-2)),
 'sthr(b): rho0 n = k^2 n/L^2 <= k n/L^2':((1,2,0,-2),(1,1,0,-2)),
 'conclusion: 2/q <= delta0 M/L':((0,0,-1,0),(0,.5,0,-1)),
 'cdyn few: k^3 n/L^5 <= k^1.5 n/L^2':((1,3,0,-5),(1,1.5,0,-2)),
 'fast: 10 <= theta q (corner, M=sqrt k)':((0,0,0,1),(0,.5,1,0)),
 'theorem cal range of p: n^-1 >= 2^-3L':((0,0,0,0),(0,0,0,0)),
}
K0=0
for name,(l,r) in req.items():
    D=[Fr(str(a))-Fr(str(b)) for a,b in zip(l,r)]
    en=D[0]-D[1]/8+D[2]/2; eK=D[1]; eL=D[3]
    if en<0: s='ok, power n^%s'%en
    elif en==0 and eK<0: need=eL/(-eK); s='critical in n, K0 > %s'%need; K0=max(K0,need)
    elif en==0 and eK==0 and eL<=0: s='ok by L^%s'%eL
    else: s='CHECK n^%s kappa-part %s L^%s'%(en,eK,eL)
    print('%-52s %s'%(name,s))
print('largest K0 needed here:',K0)
