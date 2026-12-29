"""Small checks for REPORT_GENERAL_CORNER.md (Sections 1-6, 8, 9, 10 of upper14_frozen.tex). One core, below one minute."""
import math, random
from fractions import Fraction as Fr
random.seed(1); e = math.e
ok = lambda name, c, *v: print(("ok   " if c else "FAIL ") + name, *v)

# 1. constants of Section 2.2 and (eta)
C2, C3 = 50, 29; C4 = 142 + 100*C3; u0 = 1e-20; w0 = u0**2; c0 = 1e-7
f = lambda u: math.sqrt(u)*math.log(e/u)
ok("C4 = 3042", C4 == 3042)
ok("(eta) second number", 4*C4*f(u0) <= 1e-4, 4*C4*f(u0)); ok("(eta) third number", 2*C4*u0 <= 1e-4)
ok("sqrt(u)ln(e/u) <= 2 on (0,1]", max(f(10**(-k/200)) for k in range(6000)) <= 2)
ok("sqrt(u)ln(e/u) increases on (0,u0]", all(f(u0*10**(-(k+1)/50)) < f(u0*10**(-k/50)) for k in range(1000)))
ok("number of blocks <= 50 ln(e/u)", max((2*math.log2(1/(c0*math.sqrt(u)))+2)/math.log(e/u) for u in (10**(-k/100) for k in range(8000))) <= 50)
ok("C2 sqrt 8 <= 142 and 2*23.1+1 <= 50", C2*math.sqrt(8) <= 142 and 2*23.1+1 <= 50)
ok("C3: (5/4) sqrt(40*12) < 28", 1.25*math.sqrt(480) < 28, 1.25*math.sqrt(480)); ok("(c2): 2 ln 9 < 4.4", 2*math.log(9) < 4.4)

# 2. the case distinction at the end of Section 8.4, logarithmic grid, all errors at their worst values
worst = {}
def h(x): return x*(1-x)/2
for i in range(0, 700):
    w = w0*10**(-i/10)
    us = [w*10**(j/40) for j in range(-40, 6000)] + [1-w0*10**(-j/10) for j in range(0, 1)] + [k/1000 for k in range(1, 1000)]
    for u in us:
        if u > 1-w or u <= 0: continue
        if u < w/4: mu, case = 0.75*w-max(w/2, h(u)), 0
        else:
            io = min(u, math.sqrt(2.01*w*w/max(1-u, w)))
            mu = w+u-(u*u+w*w)/2-6e-4*u-io-max(h(w), h(u))   # h(1-w)=h(w)
            case = (1 if u <= w else 2) if u <= u0 else (3 if u <= .9 else 4)
        worst[case] = min(worst.get(case, 9), mu/max(w, u))
ok("min of mu/max(w,u) >= 1/10 in all cases", min(worst.values()) >= .1, {k: round(v, 3) for k, v in sorted(worst.items())})

# 3. Lemma 6 (cups with Gamma) and Lemma 7 (growth since the last completed service, also inside a round)
bad6 = bad7 = 0; m6 = m7 = 0.
for n in (5, 20, 100, 400):
    for G in {1, 2, max(1, n//10), n//2, n-1}:
        for mode in range(4):
            cup = [0.]*n; left = n
            for r in range(4*n):
                if mode == 0: v = [random.random()**8 for _ in range(n)]
                elif mode == 1: v = [1.]*n
                elif mode == 2: k = max(1, n-r*G) if r*G < n else n; o = sorted(range(n), key=lambda i: -cup[i])[:k]; v = [0.]*n; [v.__setitem__(i, 1.) for i in o]
                else: v = [0.]*n; v[max(range(n), key=lambda i: cup[i])] = 1.
                s = sum(v); cup = [c+x/s for c, x in zip(cup, v)]
                for i in sorted(range(n), key=lambda i: -cup[i])[:G]: cup[i] = 0.
                x = max(cup)*G/(math.log(n)+2); m6 = max(m6, x); bad6 += x > 1+1e-9
for n in (5, 20, 100):
    for mode in range(3):
        for R in (1, 3, 7):
            ch = [0.]*n; at = [0.]*n; done = [0.]*n   # change, change at last start, change at the start of the last completed service
            for r in range(5*n):
                if r: done[z] = at[z]                  # the round of z is over
                z = max(range(n), key=lambda i: ch[i]-at[i]); at[z] = ch[z]
                for t in range(R):
                    if mode == 0: v = [random.random()**8 for _ in range(n)]
                    elif mode == 1: v = [0.]*n; v[z] = 1.   # everything on the vertex that is being served
                    else: v = [0.]*n; o = sorted(range(n), key=lambda i: at[i]-ch[i])[:max(1, n-(r % n))]; [v.__setitem__(i, 1.) for i in o]
                    s = sum(v)*R; ch = [c+x/s for c, x in zip(ch, v)]
                    x = max(c-d for c, d in zip(ch, done))/(math.log(n)+4); m7 = max(m7, x); bad7 += x > 1+1e-9
ok("Lemma 6, largest quotient content/bound", bad6 == 0, round(m6, 3)); ok("Lemma 7, largest quotient growth/bound", bad7 == 0, round(m7, 3))

# 4. Proposition 15: exact algebra of the growth part, and the elementary inequalities
bad = 0
for _ in range(300):
    n = random.randint(4, 7); V = range(n); beta = Fr(random.randint(200, 210), 100); r = lambda: Fr(random.randint(0, 4), random.randint(1, 5))
    D = [[r() if random.random() < .5 else Fr(0) for _ in V] for _ in V]; d = [[r() if random.random() < .3 else Fr(0) for _ in V] for _ in V]
    w = [[Fr(0)]*n for _ in V]
    for x in V:
        for y in range(x): w[x][y] = w[y][x] = r()
    Q = lambda A, x, y: beta/(2*n)*sum(A[x][k]*A[y][k] for k in V)
    A = [[D[x][k]+d[x][k] for k in V] for x in V]
    lhs = sum(w[x][y]*(Q(A, x, y)-Q(D, x, y)) for x in V for y in range(x))
    gain = beta/(2*n)*sum(d[x][k]*sum(w[x][y]*D[y][k] for y in V) for x in V for k in V)
    third = beta/(2*n)*sum(w[x][y]*d[x][k]*d[y][k] for x in V for y in range(x) for k in V)
    bad += lhs != gain+third
ok("sum w dQ = (beta/2n) sum dD Gain + third product, exact, 300 cases", bad == 0)
ok("e^z-1 <= 2(1-e')d+4d^2 for z = 2(1-e')d, d <= 1/2", all(math.expm1(2*(1-ep)*k/2000) <= 2*(1-ep)*k/2000+4*(k/2000)**2+1e-15 for k in range(1001) for ep in (0, 1e-6, 1e-3, .1, .5)))
ok("(1-4x)^2 >= 1-8x", all((1-4*x)**2 >= 1-8*x for x in (k/4000 for k in range(1001))))

# 5. powers of L: with kappa^2 q = L^26, kappa = L^-a, every comparison lhs <= rhs as exponents (a >= 26), one power of L to spare
def E(a, k, q, l): return k*(-a)+q*(26+2*a)+l       # exponent of kappa^k q^q L^l; n counts as q^2
T = {"count(a): (Lqn)^1/2 <= kappa n/L^10": ((0, 1.5, .5), (1, 2, -10)), "loads: L^13/kappa <= l": ((-1, 0, 13), (1, 1, -12)),
     "(serv): L^16 q/kappa^2 <= n/L": ((-2, 1, 16), (0, 2, -1)), "d_op <= kappa n/L^10": ((-1, 1, 7), (1, 2, -10)),
     "d_cl <= sqrt(kappa) n/L": ((-1, 1, 14), (.5, 2, -1)), "waste error": ((-1.5, 1, 14), (.5, 2, -5)), "hits outside of G": ((-1.5, 1, 16), (.5, 2, -1)),
     "Err of Lemma 31, first term": ((-2, -1, 5), (0, 0, -6)), "window list": ((-.5, 0, 7), (1, 1, -3)), "waste list": ((-.5, 1, 8), (-.5, 1, 10)),
     "flags L^8 q/kappa <= kappa n L^-5": ((-1, 1, 8), (1, 2, -5)), "Lemma 22(a) q^2 L^-5/q <= q": ((0, 1, -5), (0, 1, 0))}
for name, (l, r) in T.items():
    s = min(E(a, *r)-E(a, *l) for a in (26, 30, 60, 200, 1000)); ok("power of L to spare: "+name, s >= 1, s)
