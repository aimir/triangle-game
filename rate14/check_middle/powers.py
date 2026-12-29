# Powers of kappa, q, L in middle.tex. Written by an AI agent. A quantity is (a,b,c) for kappa^a q^b L^c; n = (2,) i.e. n ~ q^2/2.
# A condition X <= Y/big is Y/X = kappa^a q^b L^-c >= C. With kappa^2 q >= L^K and kappa <= L^-K (kappa^a q^b=(kappa^2 q)^b kappa^(a-2b)):
# if a<=2b it holds as soon as K*(b+(2b-a)) > c ; if a>2b one also needs a lower bound for kappa.
from fractions import Fraction as F
def m(*x): return tuple(map(sum,zip(*x)))
def p(x,k): return tuple(k*z for z in x)
k,q,L=(1,0,0),(0,1,0),(0,0,1); n=(0,2,0); one=(0,0,0)
def show(name,X,Y):
    a,b,c=m(Y,p(X,-1)); c=-c
    if a==b==0: s='only L^%d >= C'%(-c)
    else:
        s='kappa^%s q^%s >= C L^%s'%(a,b,c)
        t=b+2*b-a if a<=2*b else None
        s+='      -> K_0 > %s'%(F(c,t) if t else '??') if t else '      -> needs more than kappa^2 q'
    print('  %-66s %s'%(name,s))
for lab,e in (('ell = kappa q/L^6  (middle.tex, step (M3))',6),('ell = kappa q/L^12 (corner.tex, step (K1))',12)):
    print(lab)
    ell=m(k,q,p(L,-e)); Th=m(p(L,3),p(k,-1)); nu=rho=m(k,p(L,-6)); b0=m(k,q,p(L,-1)); ms=m(k,n,p(L,-5)); Lam=m(n,p(L,7),p(k,-1))
    show('load: Gamma=10qL/ell <= ell',m(q,L,p(ell,-1)),ell)
    show('load: alpha^3 2q <= ell, alpha=C kappa/L',m(p(k,3),p(L,-3),q),ell)
    show('load: Theta > 2 C_0 L^2',p(L,2),Th)
    show('fast: |A|/b_0 <= eps_0 q',m(nu,n,p(b0,-1)),q)
    show('partners(a): |A_{i-1}|/b_0 <= eps_0 q',m(nu,n,p(b0,-1)),q)
    show('change: clock growth in a round (N=m_*/b_0 turns) * L <= eps_0',m(ms,p(b0,-1),p(q,-1),L),one)
    show('change: rounding term 20/q*L <= eps_0',m(p(q,-1),L),one)
    show('slow: n/rho_0 <= Lambda',m(n,p(rho,-1)),Lam)
    show('slow: nL <= Lambda',m(n,L),Lam)
    show('mflag: n Theta <= Lambda',m(n,Th),Lam)
    show('mflag (F1): L^2 q/rho_0 <= m_*',m(p(L,2),q,p(rho,-1)),ms)
    show('mflag (F2),(F3): L q Lambda/n <= m_*',m(L,q,Lam,p(n,-1)),ms)
    show('mflag (F2) hits: ell q <= xi n/16',m(ell,q),n)
    show('mflag (F3): ell q <= m_*',m(ell,q),ms)
    show('mflag (F3): L^2 q <= m_*',m(p(L,2),q),ms)
    show('serv: L q (n/ell)(3Theta/q) <= n/L',m(L,q,n,p(ell,-1),Th,p(q,-1)),m(n,p(L,-1)))
    show('last (c),(d): ell q <= o(n)',m(ell,q),n)
    show('last: L^2 q <= o(n)',m(p(L,2),q),n)
    show('short: nu n, rho_0 n <= m_*',m(nu,n),ms)
    show('short: L^2 q <= kappa n L^-6',m(p(L,2),q),m(k,n,p(L,-6)))
    show('claims: 5 b_0 <= kappa q/10',b0,m(k,q))
