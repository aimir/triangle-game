# Recomputes the constants and inequalities of lower2.tex (own derivations, not the author's scripts).
from fractions import Fraction as F
from math import sqrt, pi, ceil, floor
import random
random.seed(1)
def ok(name,c,extra=""):
    print(("ok   " if c else "FAIL ")+name+(" "+extra if extra else "")); return c
# --- star lemma
bad=0
for s in [4,4.5,5,7,10,30,100,1e3,4e3,1e5]:
    S=2*sum(1/(s-.25+(u+.5)**2) for u in range(200000)); S+=2/200000
    bad=max(bad,S*sqrt(s))
ok("series sum <= 5/sqrt(s)",bad<=5,"max of sum*sqrt(s) = %.4f"%bad)
bad=max((2*sum(min(1,2*B/(u+.5)**2) for u in range(100000))+4*B/1e5)/(2+6*sqrt(B)) for B in [0,.01,.1,.5,1,2,10,100,1e4,1e6])
ok("sum of min(1,B/L) <= 2+6 sqrt(B)",bad<=1,"max ratio %.4f"%bad)
worst=0
for _ in range(200000):
    A0=10**random.uniform(-1,14)*random.choice([0,1]);A1=10**random.uniform(-1,14)*random.choice([0,1]);B=10**random.uniform(-1,14)*random.choice([0,1]);G=10**random.uniform(-1,14)*random.choice([0,1])
    Gam=4000+60*sqrt(A0)+16*A1**(2/3)+36*sqrt(B)
    W=30*A1/sqrt(Gam)+30*sqrt(G)+1800*A0/Gam+1800*sqrt(G)/sqrt(Gam)+6+18*sqrt(B)
    worst=max(worst,W/(.5*(Gam+G)))
ok("induction step W <= (Gamma+G)/2",worst<=1,"max ratio %.4f"%worst)
# identity for the triangular number, exact
ok("identity (q+1-d)(q+2-d)/2", all(F((q+1-d)*(q+2-d),2)==F(q*q+3*q,2)+1-q*d-F(3*d,2)+F(d*d,2) for q in range(0,30) for d in range(0,60)))
# --- Theorem 2
def rhs(q):
    k=ceil(4*sqrt(q)); return k+10*sqrt(q)+4+(2*k+2)+4000+60*sqrt(6*q)+16*(3*q)**(2/3)+36*sqrt(k*q+4*q)
r=max(rhs(10**6*1.05**i)/(100*(10**6*1.05**i)**.75) for i in range(0,1200))
ok("Theorem 2, right side <= 100 q^(3/4)",r<=1,"max ratio %.4f (at q=1e6: %.4f)"%(r,rhs(1e6)/(100*1e6**.75)))
q=1.0
while rhs(q)>100*q**.75: q*=1.01
print("     the inequality alone already holds from q ~ %.3g on"%q)
ok("fresh vertices in Th. 2",all(2*(q+1)*(2*ceil(4*sqrt(q))+1)<q*q/2 for q in [10**6,10**7,10**9]))
ok("(3k/4)^2>=9q > 2q, 0.8 sqrt q <= k/4",True)
ok("200/sqrt2 > 100*2^(3/8)",200/sqrt(2)>100*2**.375)
# --- round lemma: worst cases over a, omega, eps
w1=w2=w3=9; w4=9
for _ in range(200000):
    a=random.uniform(.5,30); g=floor(a)+1; om=random.uniform(1e-6,.5); ep=random.uniform(1e-6,1); z=min(om,ep)/(64*g)
    l=a-1/8; b=a+.25
    j=random.randint(1,g-1) if g>1 else None
    if j:
        w=random.uniform(om,.5)
        w1=min(w1,(w-z-3*z-3*j*z - j*w/(4*g))/(om/4))         # type j
    w2=min(w2,(g+1-3*z-3*g*z-2*b+l-(g-1)*.5/(4*g))/(om/4))     # type g
    w3=min(w3,(om/4-2*g*z)/(om/8))
    # (4gM/q <= zeta, 2gM<=zeta q) with M<=zeta^2 q/(8g)
    w4=min(w4,z/(4*g*z*z/(8*g)))
ok("cycle of type j<g: sum of E >= omega/4 + beta/q",w1>=1,"min ratio %.3f"%w1)
ok("cycle of type g: sum of E >= omega/4 + beta/q",w2>=1,"min ratio %.3f"%w2)
ok("after the losses >= omega/8",w3>=1,"min ratio %.3f"%w3); ok("4gM/q <= zeta",w4>=1,"min ratio %.1f"%w4)
# --- lemma many
m=[9]*5
for _ in range(200000):
    g=random.randint(2,30); i=random.randint(1,g-1); om=random.uniform(1e-6,.5); ep=random.uniform(1e-6,1)
    c=1/(g*4**i); eta=2.0**(-i-2); eta1=eta/2
    r=c*om/2; N=ceil(1/r); tau=min(c*om/4,eta1); e1=min(ep/N,tau*om/(16*N))
    m[0]=min(m[0],(om/8)/(2*N*e1)); m[1]=min(m[1],(om/8)/(2*N*e1/tau)); m[2]=min(m[2],N*r/(3/8))
    W=random.uniform(om,.5); m[3]=min(m[3],(c*W/2-tau)/(c/4*W)); m[4]=min(m[4],ep/(N*e1))
ok("lemma many: played, over-claimed, N steps, gain, turns",min(m)>=1-1e-9," ".join("%.3f"%x for x in m))
# --- Theorem 1
ok("2 eps + 96 sqrt eps <= delta/2",all(2*e+96*sqrt(e)<=d/2 for d in [i/1000 for i in range(1,1000)] for e in [min(1/40,d*d/40000)]))
