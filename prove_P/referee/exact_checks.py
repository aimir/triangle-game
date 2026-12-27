"""Exact checks (fractions only, no floats in any decision) of the algebra and constants of Lemma 'static'.
Identities between polynomials/rational functions are verified at more rational points than the degree, which proves them."""
from fractions import Fraction as F
from math import isqrt
ok=True
def chk(name,cond,info=""):
    global ok; ok&=bool(cond); print(("ok   " if cond else "FAIL ")+name,info)
def sq(x,n=10**30):            # rational enclosure lo<=sqrt(x)<=hi
    x=F(x); k=isqrt(x.numerator*n*n//x.denominator); return F(k,n),F(k+1,n)
fl=lambda x:"%.8f"%float(x)
t0lo,t0hi=sq(F(3,5)); assert t0lo**2<=F(3,5)<=t0hi**2
pts=[F(k,37) for k in range(1,37)]           # 36 points in (0,1)
tau=lambda c:4*c/(4+c*c)
# ---------- parameters
for c in pts:
    b_over_a=1/c+c/4-1
    assert tau(c)*(1+b_over_a)==1                                   # a=tau(1-kappa)
    assert b_over_a-F(1,4)==(1-c)*(4-c)/(4*c)                       # G/a
    assert 1-F(5,4)*tau(c)==tau(c)*(b_over_a-F(1,4))                # G/(1-kappa)=Gamma
    mu=(4-c)/(8*c); G=(1-c)*(4-c)/(4*c)
    assert 2*(1-c)/G==8*c/(4-c)==1/mu
    assert 1-2*mu*(2*c-1)==(4-5*c+2*c*c)/(4*c)
    K=1+(1-c)*(4-c)/(2*c)
    assert K==(4-3*c+c*c)/(2*c)==(1-2*mu*(2*c-1))+2*mu
    assert F(1,2)*(1-2*mu*(2*c-1))+mu+F(1,2)==(1+K)/2
    assert K*tau(c)**2==8*c*(4-3*c+c*c)/(4+c*c)**2
    lhs=2*tau(c)-F(5,2)*tau(c)**2+2*c*tau(c)**2-F(6,5)*c
    br=F(64,5)-40*c+F(152,5)*c*c-F(6,5)*c**4
    assert lhs==c/(4+c*c)**2*br
print("ok   parameter identities (tau, G, Gamma, mu, K, (R tau)^2, A^2-t0^2 d^2)")
chk("4-5c+2c^2>0",25-32<0)
# ---------- (E) table, exact
def Emin(k0,rmax):                      # lower bound of 2P0^2(1-2/3 P0 r)
    P=t0lo+(1-t0lo)*k0                 # P0 is increasing in t0 (coefficient 1-kappa>=0)
    assert t0hi*rmax+(1-t0hi)*rmax<1
    return 2*P*P*(1-F(2,3)*P*rmax)
for nm,k0,rm,claim in [("k<=1/4",F(0),F(1,4),F(104,100)),("1/4..2/5",F(1,4),F(2,5),F(107,100)),("k>=2/5",F(2,5),F(1,2),F(106,100))]:
    chk("(E) "+nm,Emin(k0,rm)>claim,fl(Emin(k0,rm)))
chk("(E) printed factors",F(1199,1000)*F(870,1000)>F(104,100) and F(1380,1000)*F(778,1000)>F(107,100) and F(1495,1000)*F(711,1000)>F(106,100)
    and 2*F(7745,10**4)**2>=F(1199,1000) and 2*F(8309,10**4)**2>=F(138,100) and 2*F(8647,10**4)**2>=F(1495,1000)
    and 1-F(2,3)*F(7745,10**4)/4>=F(870,1000) and 1-F(2,3)*F(8309,10**4)*F(2,5)>=F(778,1000) and 1-F(8647,10**4)/3>=F(711,1000)
    and t0lo>F(7745,10**4) and t0lo+(1-t0lo)/4>F(8309,10**4) and t0lo+(1-t0lo)*F(2,5)>F(8647,10**4))
# ---------- case I : 4/5+k/5>=P0
chk("case I: 4/5>=t0",F(4,5)>t0hi)
# ---------- case II : psi
psi=lambda c:8*c*(4-3*c+c*c)-F(3,5)*(4+c*c)**2
chk("psi(1/2)=0.1625, psi(1)=1",psi(F(1,2))==F(1625,10**4) and psi(F(1))==1)
h=F(1,1000)   # psi''(c): 4th degree -> exact through the coefficients
# psi = 32c-24c^2+8c^3-0.6(16+8c^2+c^4)
P=[-F(48,5),F(32),-24-F(24,5),F(8),-F(3,5)]
assert all(sum(p*c**n for n,p in enumerate(P))==psi(c) for c in pts)
chk("psi'' coefficients",[2*P[2],6*P[3],12*P[4]]==[F(-576,10),F(48),F(-72,10)])
chk("psi''<0 on [1/2,1] (it increases there, value at 1)",-F(576,10)+48-F(72,10)<0 and 48-F(144,10)*1>0)
# ---------- case III
chk("tau(1/2)=8/17",tau(F(1,2))==F(8,17))
chk("r<=8/25: a kappa=r",F(8,17)*(1-F(8,25))==F(8,25))
m=F(6,5)-F(4,5)*t0hi*F(8,25); chk("6/5-4/5 t0 r >=1.001",m>=F(1001,1000),fl(m))
chk("L: 2/tau-3/2>=2.75>1.6^2",F(17,4)-F(3,2)==F(11,4) and F(11,4)>F(256,100))
chk("L^3/2-3L/2+t0>0 at 1.6",F(16,10)**3/2-F(3,2)*F(16,10)+t0lo>0,fl(F(16,10)**3/2-F(3,2)*F(16,10)+t0lo))
br=lambda c:F(64,5)-40*c+F(152,5)*c*c-F(6,5)*c**4
chk("bracket at 1/2 = 0.325",br(F(1,2))==F(325,1000)); chk("bracket decreasing: -40+60.8c<=-9.6",-40+F(608,10)/2<0)
chk("B, first range: 1-t0-tau/4>0.1",1-t0hi-F(2,17)>F(1,10),fl(1-t0hi-F(2,17)))
# threshold t0 A1<2tau <=> tau>12/49
chk("threshold 12/49",F(3,5)*2==(4+F(3,5)*F(3,2))*F(12,49))
for tt in pts: assert (1-F(5,4)*tt)-F(3,5)*(2*tt-F(3,2)*tt*tt)/(4*tt)==F(7,10)-F(1025,1000)*tt
for tt,cl in [(F(12,49),F(21,100)),(F(8,17),F(19,100))]:
    s=sq(2*tt)[0]; v=F(7,10)-F(1025,1000)*tt-t0hi+t0lo*s; chk("B, second range at "+str(tt),v>cl,fl(v))
# identity (III) -> E, checked with exact squares: E(u,l,A)*tau*u = tau k+j+rho^2-t0 rho(k+1), k=uA, rho=tau u s, l=s^2
for a_ in range(1,6):
  for b_ in range(1,6):
    for c_ in range(1,6):
      u,s,A,t=F(a_,7),F(b_,8),F(c_,9),F(a_+b_,31); Gm=1-F(5,4)*t; T=F(3,4) # T: any number in place of t0
      k,rho,j=u*A,t*u*s,t*Gm*u*u
      assert t*k+j+rho**2-T*rho*(k+1)==t*u*((1-T*u*s)*A+u*(Gm+t*s*s)-T*s)
      L=F(9+a_,7); rho=F(b_,9); j=rho**2*(L*L-1)/2
      assert t*rho*L+j+rho**2-T*rho*(rho*L+1)==rho*(t*L+rho*((L*L+1)/2-T*L)-T)
print("ok   identities (III)->L-form and (III)->E")
print("ALL OK" if ok else "SOME CHECK FAILED")
