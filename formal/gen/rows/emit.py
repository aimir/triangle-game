"""Rounds the output of search.cpp, checks it in exact arithmetic with the same formulas as
TriangleGame/Row/CertCheck.lean, and writes TriangleGame/Row/CertData1.lean, CertData2.lean, ...

    python3 emit.py cells.txt [output folder]

See search.cpp for the other steps. Nothing here is trusted: Lean checks the result."""
import math, os, subprocess, sys
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__))
sys.setrecursionlimit(10000)
U = 10**12
C9 = [U // (2 * k + 1) for k in range(9)]
FILES = [(1, 3), (4, 6), (7, 9), (10, 13), (14, 19)]

def lnl(a, b):
    e = (a // b).bit_length() - 1
    d = b * 2**e
    t = (a - d) * U // (a + d)
    u = t * t // U
    h = C9[8]
    for k in range(7, -1, -1):
        h = C9[k] + u * h // U
    return e * 693147180300 + 2 * t * h // U

def ln_lo(x):
    return F(lnl(x.denominator, x.numerator), U)

def ln_hi(x):
    if x == 1:
        return F(0)
    n, d = x.numerator, x.denominator
    e = (d // n).bit_length()
    return e * F(6931471808, 10**10) - F(lnl(n * 2**e, d), U)

class Side:
    def __init__(s, v):
        s.K, s.om, s.al, s.a1, s.ga, s.l, s.z = v
        s.k = s.K - s.al
        s.e = round(math.exp(-7 * float(s.z)) * 10**9)
        s.ez = F(s.e, 10**9)
        s.f = [float(t) for t in (s.k, s.a1, s.ga, s.al)]

def cut(x):
    return x if 0 < x <= 1 else F(1)

def rest_sup(r, w, q):
    Q = r.ga * q
    Y = min(F(1), Q / r.a1)
    s = max(F(0), min((-(w + r.a1) * r.ez if r.ez <= Y else -w * r.ez - Q) - r.l, r.om * r.z))
    c = r.l + s
    if w + r.a1 < 0 and c / -(w + r.a1) <= Y:
        a, b = cut(c / -(w + r.a1)), cut(Y)
    else:
        a = b = cut(min(F(1), (c + Q) / -w) if w < 0 else F(1))
    return r.al + 7 * r.z * s - c * (1 + ln_lo(a)) - Q * (1 + ln_lo(b)) + max(0, Q / b - r.a1, Q / b + c / a + w)

def type_a(k, w):
    return 0 if k <= 2 * w else -2 * w if 2 * w <= -k else (k - 2 * w)**2 / (4 * k)

def type_b(k, w, e):
    return 2 * e if k - w - e <= 2 * e else (k - w + e)**2 / (4 * (k - w - e))

def play(r, w, f, c, lam):
    return r.ga * (c + f * (lam - 1)) - (1 - f) + max(type_a(r.k, w), type_b(r.k, w, r.a1 * (1 - f)))

def tangent(r, o, w, w2, q, f1, f2):
    """The best point of the tangent of f ln(1/f); q = None stands for infinity."""
    k, a1, ga, _ = o.f
    if q == 0 or ga == 0:
        return F(1)
    if q is None and f2 == 1 and max(play(o, w2, f, F(1), F(0)) for f in (f1, f2)) <= 0:
        return F(1)
    q, wt = (1., 0.) if q is None else (float(q), float(w + r.al))
    f1, f2, w2 = float(f1), float(f2), float(w2)
    v = lambda f: -wt * f + q * (-(1 - f) - ga * f + max(type_a(k, w2), type_b(k, w2, a1 * (1 - f))))
    x = (v(f2) - v(f1)) / (q * ga * (f2 - f1))
    return F(round(min(f2, max(f1, 1e-9, math.exp(max(-50, min(1, x))))) * 10**18), 10**18)

def half(r, o, w, w2, q1, q2, f1, f2, c1, c2):
    def end(q, c):
        lam = ln_hi(c)
        return rest_sup(r, w, q) + max(q * play(o, w2, f, c, lam) - (w + r.al) * f for f in (f1, f2))
    if q2 is None:
        assert max(play(o, w2, f, c2, ln_hi(c2)) for f in (f1, f2)) <= 0
        return end(q1, c1)
    return max(end(q1, c1), end(q2, c2))

def main():
    table = [[F(t) for t in l.split()] for l in
             subprocess.run([sys.executable, os.path.join(here, 'table.py')], capture_output=True, text=True, check=True).stdout.splitlines()]
    out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(here, '../../TriangleGame/Row')
    toks = iter([l.split() for l in open(sys.argv[1])])
    text, total = {}, 0
    for n, v in enumerate(table, 1):
        a, b, y0 = Side(v[1:8]), Side(v[8:15]), v[0]
        assert next(toks) == ['LINE', str(n)]
        stat = [0, None]
        def tree(box):
            t = next(toks)
            if t[0] == 'S':
                k, m = int(t[1]), F(float(t[2]))
                l, r = list(box), list(box)
                l[2 * k + 1] = r[2 * k] = m
                m *= 2**20
                assert m.denominator == 1
                l = tree(l)
                return '(.s%s %d %s %s)' % ('pqfg'[k], m.numerator, l, tree(r))
            p1, p2, q1, q2, f1, f2, g1, g2 = box
            W, W2 = (round(F(x) * 10**9) for x in t[1:])
            w, w2 = F(W, 10**9) - a.al, F(W2, 10**9) - b.al
            c = [tangent(a, b, w, w2, q, f1, f2) for q in (q1, q2)] + [tangent(b, a, w2, w, p, g1, g2) for p in (p1, p2)]
            s = half(a, b, w, w2, q1, q2, f1, f2, *c[:2]) + half(b, a, w2, w, p1, p2, g1, g2, *c[2:]) - y0
            assert s <= 0
            stat[0] += 1
            stat[1] = s if stat[1] is None else max(stat[1], s)
            return '(.lf %d %d %s)' % (W, W2, ' '.join(str((x * 10**18).numerator) for x in c))
        s = tree([F(0), None, F(0), None, F(0), F(1), F(0), F(1)])
        text[n] = (a.e, b.e, s)
        total += stat[0]
        print('line %2d: %4d boxes, largest excess %.2e' % (n, stat[0], float(stat[1])))
    print('total', total)
    for i, (l0, l1) in enumerate(FILES, 1):
        with open(os.path.join(out, 'CertData%d.lean' % i), 'w') as f:
            f.write('module\n\npublic import TriangleGame.Row.CertCheck\n\n')
            f.write('/-! Part of the certificate for `KindBound`: lines %d to %d of the table. Written by `gen/rows/emit.py`. The kernel of\n' % (l0, l1))
            f.write('Lean checks the numbers. -/\n\n@[expose] public section\n\nset_option maxRecDepth 100000\nset_option linter.style.longLine false\n\n')
            f.write('namespace TriangleGame.Row.Cert\n')
            for n in range(l0, l1 + 1):
                ea, eb, s = text[n]
                f.write('\ndef tree%d : Tr :=\n  %s\n\ntheorem line%d : lineOk table[%d] %d %d tree%d = true := by\n  decide +kernel\n' % (n, s, n, n - 1, ea, eb, n))
            f.write('\nend TriangleGame.Row.Cert\n')

main()
