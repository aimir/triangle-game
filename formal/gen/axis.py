"""Find the multipliers for the lemma near the axes (e <= 1/256) and write them as a Lean term.

usage: axis.py OUT.lean        (needs numpy and scipy)

Notation of the paper: delta = d e, eps = b e, Delta = theta d^2 e^2. For fixed multipliers the lower
bound F for (1 - S)/e is concave in d and in b and linear in theta, so on a box its minimum is at
a corner. The boxes are found with floating point numbers; Lean checks the corners exactly.
"""
import sys
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import minimize

e = 1 / 256
KB = Q(65535, 65536)
TAB = [(Q(0), Q(0)), (Q(1), Q(0)), (Q(3, 4), Q(2, 7)), (Q(1, 2), Q(6931, 10000)),
       (Q(1, 4), Q(13862, 10000)), (Q(1, 8), Q(20793, 10000))]
GOAL = Q(361, 1000)

def F(d, b, th, E, l, mu1, K, r0, mu2, mu3, one=1.):
    e = one / 256
    lam = one * 36 / 100
    KK = K * 65535 / 65536
    g = E * (1 + l - one / (2 * mu1))
    c = -g * r0 / (2 * lam) - E * K / lam - mu3 * K / lam / 2
    al = e + g / (2 * r0)
    be = E * mu1 / (2 * KK) + mu2 / KK / 2
    ga = e / (2 * mu2) + e / (2 * mu3)
    return c + d + g * b - d * d * (al * (1 - th) + be * th + ga) - b * b * (e / 2 + ga)

def corners(bx):
    d1, d2, b1, b2, t1, t2 = bx
    return [(d, b, t) for d in {d1, d2} for b in {b1, b2} for t in {t1, t2}]

def solve(bx):
    cs = [tuple(map(float, c)) for c in corners(bx)]
    best = (-9.,)
    for i, (E, l) in enumerate(TAB):
        Ef, lf = float(E), float(l)
        def obj(p):
            if np.abs(p).max() > 12: return 9.
            x = np.exp(p)
            if x[1] > .9 or 1 + lf < 1 / (2 * x[0]): return 9.
            return -min(F(*c, Ef, lf, *x) for c in cs)
        for s in ((1, .1, .3, .1, .1), (3, .3, .1, .06, .06), (2, .02, .3, .1, .3)):
            m = minimize(obj, np.log(s), method='Nelder-Mead', options=dict(maxiter=250, xatol=1e-3, fatol=1e-4))
            if -m.fun > best[0]:
                best = (-m.fun, i, np.exp(m.x))
        if best[0] > .37: break
    if best[0] < float(GOAL): return None
    i, x = best[1:]
    for dg in (2, 3, 4):
        q = [Q('%.*g' % (dg, v)) for v in x]
        E, l = TAB[i]
        if q[1] <= Q(9, 10) and 1 + l >= 1 / (2 * q[0]) and all(F(*c, E, l, *q, one=Q(1)) >= GOAL for c in corners(bx)):
            return i, q
    return None

cnt = [0]
def tree(bx, depth=0):
    if depth > 14: raise SystemExit('no multipliers for %s' % (bx,))
    r = solve(bx)
    if r:
        cnt[0] += 1
        return '(.lf %d %s)' % (r[0], ' '.join('(%d / %d)' % (v.numerator, v.denominator) if v.denominator > 1 else str(v) for v in r[1]))
    d1, d2, b1, b2, t1, t2 = bx
    h = 0 if d2 - d1 >= .6 * (t2 - t1) else (1 if b2 - b1 >= .6 * (t2 - t1) else 2)
    m = (bx[2 * h] + bx[2 * h + 1]) / 2
    l, u = list(bx), list(bx)
    l[2 * h + 1] = m; u[2 * h] = m
    return '(.%s (%d / %d)\n%s\n%s)' % (('sd', 'sb', 'st')[h], m.numerator, m.denominator, tree(l, depth + 1), tree(u, depth + 1))

if __name__ == '__main__':
    one, zero = Q(1), Q(0)
    t1 = tree([zero, one, one, one, zero, one]); n1 = cnt[0]
    t2 = tree([one, one, Q(16, 25), one, zero, one])
    print('boxes', n1, cnt[0] - n1)
    open(sys.argv[1], 'w').write('-- b = 1\n' + t1 + '\n-- d = 1\n' + t2 + '\n')
