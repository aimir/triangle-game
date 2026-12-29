"""All requirements on mu, R, eps, nu=xi, n that I found in Part II of sqrt2_poly.tex, with my own explicit constants.
greedy(kappa): takes each parameter as large as the requirements allow, in the order mu, 1/R, eps, nu=xi, 1/n.
Part 1: slopes for kappa -> 0 (power of kappa for each parameter; 1/slope(1/n) is the exponent c of the proof as written).
Part 2: is the literal choice (B:choice), powers of kappa/2 with absolute exponents, consistent for kappa from 1 to 1e-30?"""
from mpmath import mp, mpf, sqrt, log, ceil
mp.dps = 30
def base(k):
    k = mpf(k); z = sqrt(k/(4+k)); be = 2+k; s = k/(4+k)
    eta = min(mpf(3)/32, z/8); C0 = 1/(eta*be); d = min(mpf(10)**-5, z*z/2, z/50)
    return dict(k=k, be=be, bn=be*mpf('1.01'), s=s, eta=eta, C0=C0, La=2*C0, T1=3*C0+2, d=d, rho=k)
# each function returns a list of ratios that have to be <= 1
def req_mu(b, mu):
    return [16*b['C0']*mu/b['d']*8, 14*b['C0']*mu/(b['eta']*b['s']), mu*(1+b['s'])*2/b['s'], 320*mu/(b['d']*b['rho'])*1.01, 16*mu/b['d']]
def req_R(b, mu, iR):
    C0, bn = b['C0'], b['bn']
    return [3*(C0+1)*iR/mu, 10*bn*C0**2*iR/(mu/2), 40*bn**2*C0**2*iR/(mu/4), 8*C0*iR/(mu/2)]
def small(b, mu, iR):                       # what an 'error' has to be below (text: mu^6/R_1^2)
    R1 = b['T1']/iR+1; return mu**6/R1**2
def req_eps(b, mu, iR, e):
    C0, bn = b['C0'], b['bn']; R1 = b['T1']/iR+1
    return [4*40*bn*C0**2*R1**4*e/small(b, mu, iR)]
def req_nu(b, mu, iR, e, nu):
    C0, bn, La = b['C0'], b['bn'], b['La']; R1 = b['T1']/iR+1; A = 4/mu; th = nu**(mpf(1)/3); S = small(b, mu, iR)
    star = R1*(2*nu+2*bn*(La+1)*th)+bn*C0*(nu+3*C0*12*bn*nu)+nu+bn*A*C0**2*12*bn*nu
    return [4*star/S, 400*nu**(mpf(1)/3)/(b['rho']*b['be'])*1.01]
def req_n(b, mu, iR, e, nu, n):
    C0, bn, La, rho = b['C0'], b['bn'], b['La'], b['rho']; R1 = b['T1']/iR+1; A = 4/mu
    m = R1**2+R1; q = sqrt(bn*n); N = n**mpf('0.01'); ln = log(n); S = small(b, mu, iR)
    st = 2*m/e**2
    lnU = st*(2*n+log(8*m*R1**3)); lnV = st*log(2*m*(3*n*R1+1+4*R1**3)); lnJ = lnV+log(R1*(n+2))
    lnQ = 3*ln+2*n*R1*ln+lnU+2*ln+n*(lnJ+1)
    lnw = n+lnQ+6*n*ln+10
    Vb = 6*n+(4*C0/N**2+8*C0/N**2)*n*q+20*bn**2*C0**4*n
    bulk = C0*((N+1)**2*q*lnw+24*n**2/N+2*(N+1)*q*Vb)/n**2           # relative error of a bulk test
    row = C0*((N+1)**2*q*(lnJ+log(C0/nu*n*R1)+10)+72*n/N+2*(N+1)*q*n**mpf('0.47'))/n
    bal = 10*La*bn*C0*bulk                                          # both balances
    pair = 10*A*La*bn*C0*bulk+20*A*C0**4*bn*C0*q/n
    flagged = (2*bulk+4*R1*bal+pair)/nu
    last = 10*A*La*bn*C0*row+10*A*C0*bn*bulk+10*La*bn/N**2+q/n
    return [nu**-2*x for x in (bulk, row, R1*bal, pair, last)] + [flagged*8/(rho*bn)/(nu/2), 4*R1*(R1*bal+pair+last)/S,
            3*C0*q/n/iR, 12/(nu**(mpf(1)/3)*q), 94/(rho*q), 13*ln/b['eta']/N, 400*ln/(rho*N**3), 40/N, (8/b['eta']+1)/N**3, n**mpf('0.46')*20*b['be']*C0**4/n**mpf('0.47'),
            4/(b['k']*sqrt(2*n))]
def largest(f, lo=-mpf(10)**7):              # largest value 10^t, t in [lo,0], with all requirements <= 1 (they are monotone)
    hi = mpf(0)
    for _ in range(80):
        mid = (lo+hi)/2
        if max(f(mpf(10)**mid)) <= 1: lo = mid
        else: hi = mid
    return mpf(10)**lo
def greedy(k):
    b = base(k); mu = largest(lambda v: req_mu(b, v)); iR = largest(lambda v: req_R(b, mu, v)); e = largest(lambda v: req_eps(b, mu, iR, v))
    nu = largest(lambda v: req_nu(b, mu, iR, e, v)); i_n = largest(lambda v: req_n(b, mu, iR, e, nu, 1/v)); return mu, iR, e, nu, i_n
if __name__ == '__main__':
    print('Part 1. slopes d log(parameter)/d log(kappa): mu, 1/R, eps, nu=xi, 1/n')
    for a, c in ((-50, -60), (-200, -210)):
        A, B = greedy(mpf(10)**a), greedy(mpf(10)**c)
        print('  kappa ~ 1e%d:' % a, [mp.nstr((log(x)-log(y))/((a-c)*log(10)), 6) for x, y in zip(A, B)])
    print('Part 2. literal powers of kappa/2')
    ks = [mpf(1), mpf('.7'), mpf('.3'), mpf('.1'), mpf('.03')]+[mpf(10)**-j for j in (2, 3, 5, 8, 12, 20, 30)]
    def find(test, K):
        while not all(max(test(base(k), k/2, K)) <= 1 for k in ks): K = int(K*1.02)+1
        return K
    K1 = find(lambda b, h, K: req_mu(b, h**K), 1)
    K2 = find(lambda b, h, K: req_R(b, h**K1, h**K), K1)
    K3 = find(lambda b, h, K: req_eps(b, h**K1, h**K2, h**K), K2)
    K4 = find(lambda b, h, K: req_nu(b, h**K1, h**K2, h**K3, h**K), K3)
    K0 = find(lambda b, h, K: req_n(b, h**K1, h**K2, h**K3, h**K4, h**-K), K4)
    print('  K1..K4, K0 =', K1, K2, K3, K4, K0, ' (steps of 2 percent); all requirements hold for', len(ks), 'values of kappa')
