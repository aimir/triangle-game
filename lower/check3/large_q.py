"""Section 1 of counting.tex: every "for large q", literally, on a logarithmic scale. Own program.
l = ln q. All N_i, T_i, Delta_i are followed through the recursion with rounding bounds in the unfavourable direction.
Question: from which q on is everything true, and which C comes out?"""
from mpmath import mp, mpf, log, exp, floor, sqrt
mp.dps = 50
al = mpf(1)/240**2; L = log
def check(l):
    """returns the list of violated inequalities for q = e^l (q is treated as a real number, roundings are estimated)"""
    q = exp(l); bad = []; K = int(floor(l/300))
    def ck(n, c):
        if not c: bad.append(n)
    m_lo, m_hi = al*q-1, al*q; N0lo, N0hi = q**mpf('1.1')-1, q**mpf('1.1')
    Nlo, Nhi = N0lo, N0hi; ST = 0; Dmax = 0
    ck("N_0>=q^1.05", Nlo >= q**mpf('1.05')); ck("Y_0 fits: n>=q^2/3>=N_0", q*q/3 >= N0hi)
    for i in range(1, K+1):
        Tlo, Thi = al*Nlo/16-1, al*Nhi/16
        N1lo, N1hi = Tlo/2, Thi/2+1
        ck("N_i>=al/40 N_{i-1}", N1lo >= al/40*Nlo)
        ck("T_i>=q^1.04", Tlo >= q**mpf('1.04')); ck("N_i>=q^1.05", N1lo >= q**mpf('1.05'))
        D = 2*Thi/m_lo+1; Dmax = max(D, Dmax); ck("Delta_i<=q^0.1", D <= q**mpf('0.1'))
        ck("half of the v are free", Nlo/2 >= m_hi+Thi)
        ck("old extra claims", K*(K+1)*q <= Nlo/16)
        # K(K+1)mq+T(q+1) < N m/4, with T <= al N/16 : divide by N
        ck("open pair", K*(K+1)*m_hi*q/Nlo + al*(q+1)/16 < m_lo/4)
        ck("bad v", 2*(K+1)*q <= Tlo/2)
        ST += Thi; Nlo, Nhi = N1lo, N1hi
    ck("sum T_i<=N_0", ST <= N0lo)
    if K >= 1:
        ck("|Y_K|>=q", Nlo >= q)
        F = 4*q**mpf('2.2'); ck("sum f<=F", (q**mpf('.1')*2+2)*N0hi*q <= F)
        A1 = F/m_lo*(K+q**mpf('.1')); ck("A_1", A1 <= 16/al*q**mpf('1.3'))
        A0 = K*((K+1)*m_hi*q+q); ck("A_0", A0 <= (K+1)**2*al*q*q)
    # final estimate, both cases, with all terms (nothing hidden in O)
        d = K+q**mpf('.1')
        rhs1 = mpf(3)/2*q+2-(K-al/2)*q+d*d/2+K*al*q+1+q**mpf('.1')+4000+60*sqrt((K+1)**2*al)*q+16*(16/al*q**mpf('1.3'))**(mpf(2)/3)
        rhs2 = mpf(3)/2*q+2-K*(1-2*al)*q+mpf(K*K)/2+K*al*q+1+4000+60*sqrt((K+1)**2*al)*q+16*(2*q**mpf('1.2'))**(mpf(2)/3)
        g = -(mpf('0.74')*K-2)*q
        ck("final estimate, case I", rhs1 <= g); ck("final estimate, case II", rhs2 <= g)
        check.margin = min((g-rhs1)/q, (g-rhs2)/q)
    return bad
first = {}
ls = [mpf(300)+mpf(k)/4 for k in range(0, 24001)]+[mpf(300*k)+e for k in range(1, 400) for e in (0, mpf('1e-9'), mpf('299.999999'))]+[mpf(10)**k for k in range(4, 9)]
nb = 0; mar = 9
for l in ls:
    b = check(l) if l < 20000 else None
    if b: nb += 1; first.setdefault(tuple(b), l)
    if b is not None: mar = min(mar, check.margin)
print("ln q from 300 to 6300 (step 1/4) and around all multiples of 300 below 20000:", nb, "values with a violated inequality", first)
print("smallest reserve in the final estimate: %s q" % mp.nstr(mar, 6))
print("al/40 per step: ln(40/al) =", mp.nstr(L(40/al), 8), "< 14.7;  14.7/300 =", 14.7/300)
print("asymptotic exponents: N_K >= q^(1.1-14.65/300) = q^%s, T_K at least 2.5 q^%s" % (mp.nstr(mpf('1.1')-L(40/al)/300, 8), mp.nstr(mpf('1.1')-L(40/al)/300, 8)))
# deduction of the theorem with the explicit constant C = 3
print("---- Theorem 1 with C = 3 for all n >= 2")
bad = 0; mn = 9
for k in range(0, 200000):
    x = mpf(1499)+mpf(k)/20                     # x = ln n
    h = x/1000-3; lq = x/2                      # q >= sqrt n
    r = mpf('0.74')*floor(lq/300)-2-h; mn = min(mn, r)
    if r < 0: bad += 1
print("0.74 floor(ln n/600)-2 >= ln n/1000-3 for ln n in [1499, 11499]: violations", bad, ", smallest difference", mp.nstr(mn, 6))
print("general: 0.74/600-1/1000 =", 0.74/600-0.001, "> 0 and -2.74 > -3")
print("ln n < 1499: ln n/1000-3 <", 1.499-3, "and the star gives sqrt(2n-2)-3/2 >= sqrt(2n)-3/2-1/sqrt(2n-2)")
