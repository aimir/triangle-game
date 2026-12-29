"""Independent bookkeeping for Part II: every 'C', C_R, C_M replaced by an explicit upper bound
(own computation), then the whole chain of requirements is tested.
All large numbers are handled through logarithms (mpmath, exponents of any size)."""
from mpmath import mp, mpf, log, exp, sqrt, ceil
mp.dps=40
def base(k):
    k=mpf(k); b=2+k; bp=1+b/2; sig=k/(4+k); z=sqrt(k/(4+k))  # =beta/beta'-1 and sqrt(1-2/beta')
    d=min(mpf(10)**-5,z*z/2,z/50); eta=min(mpf(3)/32,z/8); C0=1/(eta*b); Lam=2*C0; T1=3*C0+2
    return k,b,bp,sig,z,d,eta,C0,Lam,T1
def reqs(k,mu,R,eps,lnM,lnnu,lnxi,lnn,uniform=False,mark=4):
    """list of (name, slack>=0 needed), slack in log scale (or relative)."""
    k,b,bp,sig,z,d,eta,C0,Lam,T1=base(k); bn=b+mpf('0.01'); L=log
    lnC1=2*b*C0**2; out=[]
    R1=ceil(T1*R)
    def le(n,lnA,lnB): out.append((n,lnB-lnA))
    # --- n large
    lq=L(b)/2+lnn/2; ln_n=lnn/100  # ln q, ln of n^{1/100}
    le('j0>=1000',L(1000),ln_n)
    # universal relative error of bulk tests (x C1) and row tests: 2000 C0^3 C1 / n^{1/100}
    lob=L(2000)+3*L(C0)+lnC1-ln_n
    le('bulk ln-term: C n^{-0.48}ln n <= n^{-.01}', L(100)+L(lnn)-mpf('0.48')*lnn,-ln_n)
    le('row V-term', L(100)+L(C0)-mpf('0.02')*lnn,-ln_n)
    le('o(1) small: due<=1.1n', L(48)-ln_n, L(mpf('0.05')))
    le('sets(b): 12 ln n/eta <= n^.01', L(12*mpf('1.01')**2*lnn/eta), ln_n)
    le('service: 42 q ln n/nn^3<=rho q/8', L(336*lnn/k), 3*ln_n)
    le('extra 7 claims', L(7/(mpf('0.075')*k)), lq)
    le('V_F row <= n^.47', L(20*C0), mpf('0.01')*lnn)
    le('n^4 tests: M<=sqrt n', lnM, lnn/2); le('n^4: C0/nu', L(C0)-lnnu, lnn/2); le('R1<=sqrt n',L(R1),lnn/2)
    # --- order of constants
    le('C1<=M',lnC1,lnM)
    le('fast: E+3<=theta q/2', L(100/(k*b))+lnnu/3, L(mpf(1)/4))
    le('Cnu<=eps', L(12*bn+1)+lnnu, L(eps))
    le('avg(c): eps+6nu<=1/R', L(2*eps), -L(R))
    le('# classes<=M', L(R1*L(C0/eps+1)+2*R1**2*L(4)/eps**2), L(lnM))
    # flags: number*(open pairs)/ (rho q/8) <= nu n q -1
    le('flags killed in a window', L(8*8*R1/(k*b))+lnM+lob-lnxi, lnnu-L(2))
    # --- errors of the table; T3 and T4 for classes and *
    cut=2*(R1**2+1)*eps                         # cut norm of D^{<=i}/C0 or H^i, incl. nu
    avgS=2*C0*4*2*cut                           # average error of S(x,y;i',j)->S(A,K;i',j)
    T3uni=bn*C0*4*C0*(1/R)*mpf('1.01') + bn*C0*mpf('0.5')*C0/R*mpf('1.01')
    T3avg=bn*C0*R1**2*avgS + bn*C0*R1*4*C0*cut + bn*C0**2*R1**2*8*cut
    T4uni=36*bn*b*C0**2/R*mpf('1.01'); T4avg=b*R1**2*C0**2*8*cut
    # exponentially small ones (as logs)
    E=[L(4)+2*lnM+L(R1)+lob, lnM+L(R1)+L(10)+lnxi, lnM+L(R1)+L(4*bn*(1+Lam))+lnnu/3,
       L(40*bn*C0**2)+lnM+lnC1+lnnu, L(10*bn*C0)+lnxi]
    lsm=L(5)+max(E)
    def tot(*a): return L(sum(a)+0)+0 if False else L(2)+max(L(sum(a)),lsm)
    if not uniform:
        t=mu**4
        le('T3 errors<=mu^4',tot(T3uni,T3avg),L(t)); le('T4 errors<=mu^4',tot(T4uni,T4avg),L(t))
        le('2mu^2+mu^3<=mu/2',L(2*mu+mu**2),L(mpf(1)/2))
        le('d_y<=mu^2 avg',tot(T3uni,T3avg),2*L(mu))
    else:
        le('T3 uniform part<=mu/2',L(T3uni),L(mu/2)); le('T4 uniform part<=mu/4... ',L(T4uni),L(mu/4))
        le('T3 average part<=mu^3/64',tot(T3avg),L(mu**3/64)); le('T4 average part<=mu^2/32',tot(T4avg),L(mu**2/32))
    # --- table -> rows
    LS=2*(C0+1)/R+7*C0*mu
    le('C mu/eta<=sigma/2',L(max(LS,C0*mu+(C0+1)/R)/eta),L(sig/2))
    le('mu(1+sigma)<=sigma/2',L(mu*(1+sig)),L(sig/2))
    le('C mu<=delta/8',L(2*(C0+1)/R+8*C0*mu+C0*mu/2+(C0+1)/R),L(d/8))
    # --- conclusion
    le('2mu<delta rho/160',L(2*mu),L(d*k/160)); le('mu+2/q<delta/8',L(mu+(2*exp(-lq) if lq<10**6 else mpf(10)**-1000)),L(d/8))
    le('2<=kappa/2 sqrt(2n)',L(4/k),(L(2)+lnn)/2)
    return out
def minslack(*a,**kw):
    r=reqs(*a,**kw); m=min(r,key=lambda p:p[1]); return m
grid=[mpf(1),mpf('0.7'),mpf('0.5'),mpf('0.3'),mpf('0.1'),mpf('0.03'),mpf('0.01'),mpf('1e-3'),mpf('1e-4'),mpf('1e-6'),mpf('1e-9'),mpf('1e-13'),mpf('1e-20')]

def text_form(K,k):
    x=mpf(2)/k; l5=-x**K[4]
    return dict(k=k,mu=x**-K[0],R=ceil(x**K[1]),eps=x**-K[2],lnM=x**K[3],lnnu=l5,lnxi=l5,lnn=x**K[5])
GROUP=[['C mu/eta<=sigma/2','mu(1+sigma)<=sigma/2','C mu<=delta/8','2mu<delta rho/160','2mu^2+mu^3<=mu/2'],
 ['T3 errors<=mu^4','T4 errors<=mu^4','d_y<=mu^2 avg'],
 ['T3 errors<=mu^4','T4 errors<=mu^4','avg(c): eps+6nu<=1/R'],
 ['# classes<=M','C1<=M'],
 ['T3 errors<=mu^4','T4 errors<=mu^4','fast: E+3<=theta q/2','Cnu<=eps'],None]
def ok(names,K):
    for k in grid:
        for n,s in reqs(**text_form(K,k)):
            if s<0 and (names is None or n in names): return False,n,k
    return True,None,None
def search():
    K=[]
    for i in range(6):
        lo,hi=1,4000
        def t(m):
            KK=K+[m]
            while len(KK)<6: KK.append(max(KK)*6+50)
            return ok(GROUP[i],KK)[0]
        assert t(hi)
        while lo<hi:
            m=(lo+hi)//2
            if t(m): hi=m
            else: lo=m+1
        K.append(lo); print('K%s (form of the text) >= %d'%(i+1 if i<5 else 0,lo),flush=True)
    print('all requirements:',ok(None,K)); return K
if __name__=='__main__': search()
