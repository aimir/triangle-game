"""Exact integer mirror of TriangleGame/GroupModel/Check.lean, and the search for the free numbers of the
certificate. Nothing here is trusted: Lean checks the result."""
import math
U = 10**12
B = 10**16
C9 = [U // (2 * k + 1) for k in range(9)]

def lnl(a, b):
    e = (a // b).bit_length() - 1 if b else 0
    d = b * 2**e
    t = (a - d) * U // (a + d)
    u = t * t // U
    h = C9[8]
    for k in range(7, -1, -1):
        h = C9[k] + u * h // U
    return e * 693147180300 + 2 * t * h // U

def ent(a, b):
    if a <= b:
        return 0
    return max(0, (a - b) - b * lnl(a, b) // U)

def area(L, w, q, s):
    st = []
    for al, l, g in L:
        a = max(0, al - w)
        b = l + s + q * g // U
        if a <= b:
            continue
        while st:
            a1, b1 = st[-1]
            a0, b0 = st[-2] if len(st) > 1 else (0, 0)
            if max(0, b - b1) * max(0, a1 - a0) <= max(0, b1 - b0) * max(0, a - a1):
                st.pop()
            else:
                break
        st.append((a, b))
    r = 0
    a0 = b0 = 0
    for a, b in st:
        r += ent(max(0, a - a0), max(0, b - b0))
        a0, b0 = a, b
    return r

def wbound(kw, L, w, q, s):
    return w + (s * s // kw + 1) + area(L, w, q, s)

def best_sigma(kw, L, n, w, q):
    """sigma that (nearly) minimises wbound: the optimality condition by bisection on z"""
    al = [(a / U, l / U + q / U * g / U) for a, l, g in L]
    W = w / U; k = kw / U / 2; N = n / U
    lo, hi = 0.0, 1.0
    for _ in range(50):
        z = (lo + hi) / 2
        f = max(a * z - b for a, b in al)
        s = min(-k * math.log(z), N)
        if W * z - f + s > 0:
            lo = z
        else:
            hi = z
    s = min(-k * math.log((lo + hi) / 2), N)
    s = min(int(s * U / 10**5) * 10**5, n)
    v = wbound(kw, L, w, q, s)
    v0 = wbound(kw, L, w, q, 0)
    return (0, v0) if v0 <= v else (s, v)

# ---------------------------------------------------------------- the function eta
KE = [0, 10**10, 5 * 10**10, 10**11, 15 * 10**10, 2 * 10**11]
KV = [0, 36 * 10**8, 235 * 10**8, 5 * 10**10, 7 * 10**10, 85 * 10**9]
KN = list(zip(KE, KV)) + [(U - e, v) for e, v in reversed(list(zip(KE, KV)))]

def knots(x):
    """(t, lower bound of eta(min(t,1-t))) for the knots t < x and for t = x"""
    out = [KN[0]]
    for (u, ru), (v, rv) in zip(KN, KN[1:]):
        if x <= u:
            break
        if v <= x:
            out.append((v, rv))
        else:
            out.append((x, (ru * (v - x) + rv * (x - u)) // (v - u)))
            break
    return out

def corner_lists(row, nu, x, i):
    """all (K + B rounded up, 2 rho) for class i, and the Pareto-maximal ones"""
    pts = [(0, 0, U), (x, 0, U), (x, x, U - x)]
    for t, r in knots(x):
        pts += [(t, 0, r), (t, t, r)]
    out = []
    for t, A, r in pts:
        num = 2 * row['w'] * (t - A) + (2 * row['el'][i] + row['eN'] + B) * U + 2 * nu * row['n'] \
            + row['sN'] * t + 2 * (A + r) * row['al'][i]
        den = row['eP'] * U + row['sP'] * t + 2 * U * row['al'][i]
        out.append((max(0, -((den - num) // U)), 2 * r))
    front = [c for c in set(out) if not any((d[0] >= c[0] and d[1] <= c[1] and d != c) for d in out)]
    # keep only what the envelope needs, if the rest is dominated one by one
    return out, sorted(front)

def lnU(z):
    """upper bound for U ln(U/z)"""
    e = (U // z).bit_length()
    return max(0, e * 693147180800 - lnl(z * 2**e, U))

# ---------------------------------------------------------------- the certificate file of the C++ program
def nu_bound(r):
    """upper bound for U * 2/r int_0^r eta^{-1}, for r <= eta(.2)"""
    t = 0
    for i in range(5):
        e0, e1, v0, v1 = KE[i], KE[i + 1], KV[i], KV[i + 1]
        if v1 <= r:
            t += (e1 - e0) * (2 * r - v0 - v1) // (2 * r) + 1
        elif v0 <= r:
            t += (r - v0) ** 2 * (e1 - e0) // (2 * r * (v1 - v0)) + 1
    return 2 * t

def dec(x):
    from decimal import Decimal
    v = Decimal(x) * U
    return int(v.to_integral_value())

def eta_f(e):
    if e >= .2: return .085
    if e <= 0: return 0.
    for i in range(5):
        if e <= KE[i + 1] / U:
            return (KV[i] + (KV[i + 1] - KV[i]) * (e * U - KE[i]) / (KE[i + 1] - KE[i])) / U

def phi_both(d):
    lo, hi = 0., 8.
    for _ in range(60):
        x = (lo + hi) / 2; t = x / 2; r = 0
        for i in range(5):
            u = min(t, KE[i + 1] / U)
            if u > KE[i] / U:
                r += (KV[i] / U + eta_f(u)) / 2 * (u - KE[i] / U)
        if t > .2: r += .085 * (t - .2)
        if 4 * r <= d * d: lo = x
        else: hi = x
    return hi

def read_cert(path):
    """the quadtree: nested tuples, leaves with their multipliers. Coordinates in units of 1/512."""
    tok = open(path).read().split()
    pos = [1 + 2 * int(tok[0])]
    leaves = []
    def nxt():
        pos[0] += 1
        return tok[pos[0] - 1]
    def tree(a, b, w):
        a1, a2, b1, b2 = a / 512, (a + w) / 512, b / 512, (b + w) / 512
        if b >= a + w: return ('order', a, b, w)
        e2 = max(b2, 1 - a1)
        if e2 <= 1 / 256: return ('axis', a, b, w)
        if 1 - a2 - b2 > eta_f(e2): return ('sum', a, b, w)
        if phi_both(1 - a1) + phi_both(1 - b1) < 1 - eta_f(e2): return ('both', a, b, w)
        t = nxt()
        if t == 'S':
            assert w % 2 == 0
            h = w // 2
            return ('split', a, b, w, [tree(a + i * h, b + j * h, h) for i in range(2) for j in range(2)])
        assert t == 'C'
        r = dec(nxt()); full = int(nxt()); m = int(nxt())
        ph = [dec(nxt()) for _ in range(m - 1)] + [0]
        rows = []
        for _ in range(2):
            e, s, om, n = (dec(nxt()) for _ in range(4))
            al = [dec(nxt()) for _ in range(m)]; el = [dec(nxt()) for _ in range(m)]
            ga = [dec(nxt()) for _ in range(m - 1)] + [0]
            rows.append(dict(eP=max(e, 0), eN=max(-e, 0), sP=max(s, 0), sN=max(-s, 0), w=om, n=n,
                             al=al, el=el, ga=ga))
        leaves.append(dict(a=a, b=b, s=w, r=r, full=full, m=m, ph=ph, rows=rows))
        return ('leaf', a, b, w, len(leaves) - 1)
    t = tree(0, 0, 512)
    assert tok[pos[0]:] in ([], ['E']), tok[pos[0]:]
    return t, leaves

# ---------------------------------------------------------------- one leaf
def quad_bound(e, s, lo, hi, shift):
    """upper bound (units U) of e x + s x^2/2 + extra(x) on [lo, hi]; extra = 0 (shift None),
    eta(x) (shift 0), eta(1-x) (shift 1). Also returns the pieces used: (u, v, extra(u), extra(v), x0)."""
    if shift is None:
        ps = [(0, 0), (U, 0)]
    elif shift == 0:
        ps = KN[:6] + [(U, KV[5])]
    else:
        ps = [(0, KV[5])] + KN[6:]
    best = None
    for (u0, c0), (v0, d0) in zip(ps, ps[1:]):
        u, v = max(lo, u0), min(hi, v0)
        if u >= v:
            continue
        cu = -((-(c0 * (v0 - u) + d0 * (u - u0))) // (v0 - u0))
        cv = -((-(c0 * (v0 - v) + d0 * (v - u0))) // (v0 - u0))
        sl = e / U + (cv - cu) / (v - u)
        if s < 0:
            x0 = int(min(max(-sl / (s / U), u / U), v / U) * U)
            q = lambda x: s * (2 * x0 * x - x0 * x0)          # s x^2 <= this, scale U^3
        else:
            q = lambda x: s * x * x
        for x, c in ((u, cu), (v, cv)):
            val = -((-(2 * e * x * U + q(x) + 2 * c * U * U)) // (2 * U * U))
            best = val if best is None else max(best, val)
    return best

def leaf_data(L):
    d = dict(L)
    R = L['r']
    d['nu'] = nu = nu_bound(R)
    a1, a2, b1, b2 = (z * U // 512 for z in (L['a'], L['a'] + L['s'], L['b'], L['b'] + L['s']))
    d['xa'] = U if L['full'] else a2
    d['xb'] = b2
    ra, rb = L['rows']
    Va0 = quad_bound(ra['eP'] - ra['eN'], ra['sP'] - ra['sN'], a1, a2, None)
    Va1 = quad_bound(ra['eP'] - ra['eN'], ra['sP'] - ra['sN'], a1, a2, 1)
    Vb0 = quad_bound(rb['eP'] - rb['eN'], rb['sP'] - rb['sN'], b1, b2, None)
    Vb1 = quad_bound(rb['eP'] - rb['eN'], rb['sP'] - rb['sN'], b1, b2, 0)
    # a few units of 1e-12 are given away, so that the rounding here and in Lean need not agree
    d['V'] = Va0, Va1, Vb0, Vb1 = Va0 + 5, Va1 + 5, Vb0 + 5, Vb1 + 5
    d['y0'] = U - max(Va0 + Vb1, Va1 + Vb0) - 1
    ln = [lnU(z) if z else 0 for z in L['ph']]
    d['side'] = []
    d['kw'] = []
    d['sorted'] = []
    for k, r in enumerate((ra, rb)):
        d['kw'].append(2 * R * (2**16 - 1) * r['w'] // 2**16 // U)
        d['sorted'].append(sorted(zip(r['al'], r['el'], r['ga'])))
        sd = []
        for i in range(L['m']):
            lo, hi = L['ph'][i], (L['ph'][i - 1] if i else U)
            llo, lhi = ln[i], (ln[i - 1] if i else lnU(U))
            tl = lo + r['ga'][i] * llo // U + 1
            th = hi + r['ga'][i] * lhi // U + 1
            crn = corner_lists(r, nu, d['xa'] if k == 0 else d['xb'], i)[1]
            sd.append((lo, hi, tl, th, crn, r['al'][i], r['el'][i], r['ga'][i]))
        d['side'].append(sd)
    d['ln'] = ln
    return d

class Fail(Exception):
    pass

def cell(d, i, i2, p1, p2, q1, q2, w, w2):
    """the numbers of one cell; returns (margin, tuple)"""
    sa = max(max(0, k - r * w // U) for k, r in d['side'][0][i][4])
    sb = max(max(0, k - r * w2 // U) for k, r in d['side'][1][i2][4])
    res = []
    sig = []
    for (kw, S, n, w0, z1, z2, side, s) in (
            (d['kw'][0], d['sorted'][0], d['rows'][0]['n'], w, q1, q2, d['side'][1][i2], sb),
            (d['kw'][1], d['sorted'][1], d['rows'][1]['n'], w2, p1, p2, d['side'][0][i], sa)):
        A = 0
        lo, hi, tl, th = side[:4]
        for z, inf in ((z1, False), (z2, z2 == 0)):
            if inf:
                if tl + s > B or th + s > B:
                    return -max(tl + s - B, th + s - B), None
                sig.append(0)
                continue
            sg, W = best_sigma(kw, S, n, w0, z)
            sig.append(sg)
            for f, T in ((lo, tl), (hi, th)):
                A = max(A, -((z * B + w0 * f - U * (W + B) - z * (T + s)) // U))
        res.append(A)
    return d['y0'] + 2 * B - res[0] - res[1], (w, w2, *sig, sa, sb, res[0])

def rnd(x, dg):
    return max(0, int(float('%.*g' % (dg, x)) * U + .5))

def solve(d, i, i2, p1, p2, q1, q2, w, w2, stat):
    """the data of a cell, starting from approximate multipliers w, w2 (floats)"""
    for dg in (5, 6, 7, 9, 12):
        mg, tp = cell(d, i, i2, p1, p2, q1, q2, rnd(w, dg), rnd(w2, dg))
        if mg >= 0:
            stat['min'] = min(stat['min'], mg)
            return ('L', tp)
    best = (mg, w, w2)
    h = 1e-3
    while h > 1e-10:
        moved = False
        for a, b in ((1 + h, 1), (1 - h, 1), (1, 1 + h), (1, 1 - h), (1 + h, 1 + h), (1 - h, 1 - h),
                     (1 + h, 1 - h), (1 - h, 1 + h)):
            mg, tp = cell(d, i, i2, p1, p2, q1, q2, rnd(best[1] * a, 14), rnd(best[2] * b, 14))
            if mg >= 0:
                stat['local'] += 1
                return ('L', tp)
            if mg > best[0]:
                best = (mg, best[1] * a, best[2] * b)
                moved = True
        if not moved:
            h /= 3
    raise Fail('leaf cell', i, i2, p1 / U, p2 / U, q1 / U, q2 / U, best[0] / U)

def solve_tree(d, i, i2, p1, p2, q1, q2, lines, pos, stat):
    c = lines[pos[0]].split()
    pos[0] += 1
    if c[0] == 'L':
        return solve(d, i, i2, p1, p2, q1, q2, float(c[1]), float(c[2]), stat)
    z = rnd(float(c[1]), 12)
    if c[0] == 'P':
        l = solve_tree(d, i, i2, p1, z, q1, q2, lines, pos, stat)
        r = solve_tree(d, i, i2, z, p2, q1, q2, lines, pos, stat)
    else:
        l = solve_tree(d, i, i2, p1, p2, q1, z, lines, pos, stat)
        r = solve_tree(d, i, i2, p1, p2, z, q2, lines, pos, stat)
    return (c[0], z, l, r)

# ---------------------------------------------------------------- Lean text
def tr_text(t):
    if t[0] == 'L':
        return '(lf ' + ' '.join(map(str, t[1])) + ')'
    return '(s%s %d %s %s)' % (t[0].lower(), t[1], tr_text(t[2]), tr_text(t[3]))

def crn_text(c):
    r = 'Crn.nil'
    for k, x in reversed(c):
        r = '(Crn.cons %d %d %s)' % (k, x, r)
    return r

def row_text(d, k):
    r = d['rows'][k]
    ls = 'Lines.nil'
    for a, l, g in reversed(d['sorted'][k]):
        ls = '(Lines.cons %d %d %d %s)' % (a, l, g, ls)
    sd = ',\n    '.join('⟨%d, %d, %d, %d, %d, %d, %d, %s⟩' % (lo, hi, al, el, ga, tl, th, crn_text(c))
                       for lo, hi, tl, th, c, al, el, ga in d['side'][k])
    return '⟨%d, %d, %d, %d, %d, %d, %d, %d,\n   %s,\n   [%s]⟩' % (
        r['eP'], r['eN'], r['sP'], r['sN'], r['w'], r['n'], d['kw'][k], d['xa'] if k == 0 else d['xb'], ls, sd)
