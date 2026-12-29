"""Exact combinatorial facts behind the smooth rows, tested on simulated games (small n, so only the
identities and the inequalities with explicit constants are tested, not the o(1) statements).
Checked, for random checkpoints s <= s' (s' plays the part of t*):
 (K1)-(K3) for the tuple at time s' with the clocks taken at time s, also without the summand 1/R;
 0 <= tau(b_i)-tau(b_{i-1}) <= 1/R+1/(nq);
 H^i_s(x,y)=1 => xy open at t_x (last time <= s with clock <= b_i);
 free claim xk of turn T, cells i,j: D~_T(k,y) >= D^{<=j-1}_s(k,y),  1[y in O_T(x)] >= H^i_s(x,y);
 (B:cellS) with the constant C0*(2/R+6q/n);
 claims in D_s^{<=j}(y,.) missing at time t_x were made in turns [t_x, t_x+5nq/R], j=j(x,y;i);
 the two rewritings in the proof of B:pair (threats = c+c, first-order growth of Q = g/n * sum c')."""
import random, math, sys
import numpy as np

def game(n, q, rng, style):
    """returns list of turns; each turn = (maker edge, threats, free, g)"""
    INF = 10**9
    closed = np.full((n, n), INF); np.fill_diagonal(closed, -1)
    kind = np.zeros((n, n), int)            # 1 maker 2 threat 3 free
    M = np.zeros((n, n), bool); g = np.zeros((n, n))
    turns = []; clocks = []; t = 0
    while True:
        op = closed == INF
        clocks.append(t/(n*q) + M.sum(1)/q + (n-1-op.sum(1))/n)
        cand = np.argwhere(np.triu(op))
        if len(cand) < 3*q: break
        if style == 0: a, b = cand[rng.randrange(len(cand))]
        else:                                # play at few vertices for a while
            c = (t//(n//2)) % n
            row = np.flatnonzero(op[c])
            if len(row): a, b = c, row[rng.randrange(len(row))]
            else: a, b = cand[rng.randrange(len(cand))]
        thr = [(b, z) for z in np.flatnonzero(M[a] & op[b]) if z != a] + [(a, z) for z in np.flatnonzero(M[b] & op[a]) if z != b]
        if len(thr) >= q: break              # hypothesis 1-S >= eta violated; stop
        f = q-len(thr); gt = n/(q*f)
        def close(x, y, k): closed[x, y] = closed[y, x] = t; kind[x, y] = kind[y, x] = k
        close(a, b, 1); M[a, b] = M[b, a] = True
        for x, y in thr: close(x, y, 2)
        op = closed == INF
        near = [(a, z) for z in np.flatnonzero(op[a])] + [(b, z) for z in np.flatnonzero(op[b])]
        rng.shuffle(near); fr = near[:f]
        if len(fr) < f:
            rest = [tuple(e) for e in np.argwhere(np.triu(op)) if a not in e and b not in e]
            rng.shuffle(rest); fr += rest[:f-len(fr)]
        for x, y in fr: close(x, y, 3); g[x, y] = g[y, x] = gt
        turns.append(((a, b), thr, fr, gt)); t += 1
    return turns, closed, kind, g, np.array(clocks)

def check(n, q, R, seed, style):
    rng = random.Random(seed)
    turns, closed, kind, g, clk = game(n, q, rng, style)
    Tend = len(turns); C0 = g.max(); R1 = math.ceil(clk.max()*R)+1; b = np.arange(R1+1)/R
    cnt = 0
    s1 = rng.randrange(Tend//2, Tend+1); s = rng.randrange(max(1, s1//3), s1+1)
    def tau(s):
        out = np.zeros((n, R1+1))
        for i in range(1, R1+1): out[:, i] = (clk[:s+1] <= b[i]+1e-12).cumsum(0)[-1]-1   # clocks are increasing
        return out
    cell = lambda c: np.maximum(1, np.ceil(c*R-1e-9).astype(int))
    tr = np.where(closed < 10**9, closed, 0); tr[tr < 0] = 0
    cx = clk[tr, np.arange(n)[:, None]]       # c^x(xy)
    CX = cell(cx); CY = CX.T
    def rows(s):
        isf = (kind == 3) & (closed < s)
        D = np.zeros((R1+1, R1+1, n, n)); X, Y = np.nonzero(isf); D[CX[X, Y], CY[X, Y], X, Y] = g[X, Y]
        H = np.ones((R1+1, n, n))
        for i in range(1, R1+1): H[i] = ~((closed < s) & (CX <= i)); H[i][np.diag_indices(n)] = 0
        return D, H
    D1, H1 = rows(s1); t0 = tau(s); t1 = tau(s1)
    assert np.allclose(t0, np.minimum(t1, s))
    assert D1.sum((0, 1)).max() <= C0+1e-9
    assert (np.diff(H1, axis=0) <= 0).all()
    assert (D1.sum(1).sum(2)/n).max() <= C0/R+3*C0*q/n+1e-9
    strip = ((closed < s1)[None] & (closed >= 0)[None] & (CX[None] == np.arange(1, R1+1)[:, None, None])).sum(2).max()/n
    assert strip <= 1/R + 3*q/n + 1e-9
    I, J, X, Y = np.nonzero(D1)
    assert (t0[X, I-1] <= t0[Y, J]).all() and (t0[Y, J-1] <= t0[X, I]).all(); cnt += len(I)
    assert (np.diff(t1, axis=1) <= n*q/R+1+1e-9).all()
    Dc = D1.sum(1).cumsum(0)                  # D^{<=i}
    O = lambda t: closed >= t
    for _ in range(40):
        x = rng.randrange(n); i = rng.randrange(1, R1+1); tx = int(t1[x, i])
        assert (closed[x][H1[i, x] == 1] >= tx).all()
        ks = [k for k in range(n) if kind[x, k] == 3 and closed[x, k] < s1]
        if ks:
            k = rng.choice(ks); T = closed[x, k]; j = CX[k, x]; ii = CX[x, k]
            Dt = np.where((kind[k] == 3) & (closed[k] < T), g[k], 0)
            assert (Dt >= Dc[j-1, k]-1e-12).all()
            assert (O(T)[x].astype(int) >= H1[ii, x]).all(); cnt += 1
        t = rng.randrange(0, s1+1); y = rng.randrange(n)
        i, j = cell(clk[t])[x], cell(clk[t])[y]
        Dt = np.where((kind[x] == 3) & (closed[x] < t), g[x], 0)
        assert abs(Dt[O(t)[y]].sum()/n-(Dc[i, x]*H1[j, y]).sum()/n) <= C0*(2/R+6*q/n)+1e-9
        # the state j(x,y;i)
        D0, _ = rows(s); D0c = D0.sum(1).cumsum(0)
        jj = max(j for j in range(R1+1) if t0[y, j] <= t0[x, i]+5*n*q/R)
        late = np.flatnonzero((D0c[jj, y] > 0) & (closed[y] >= int(t1[x, i])))
        assert all(closed[y, z] <= t1[x, i]+5*n*q/R for z in late); cnt += 1
    # rewriting in B:pair
    for _ in range(5):
        t = rng.randrange(1, s1); (a, c), thr, fr, gt = turns[t]
        Dt = np.where((kind == 3) & (closed < t), g, 0); Mt = (kind == 1) & (closed < t); Ot = O(t) & ~np.eye(n, dtype=bool)
        w = np.random.default_rng(seed).random((n, n)); w = w+w.T
        cc = lambda x, k: w[x][Ot[x] & Mt[k]].sum()
        assert abs(sum(w[e] for e in thr)-cc(a, c)-cc(c, a)) < 1e-9
        De = np.zeros((n, n))
        for x, y in fr: De[x, y] = De[y, x] = gt
        lhs = (w*Ot*((De@Dt+Dt@De)/n)).sum()/2
        rhs = gt/n*sum((Dt[k]*w[x]*Ot[x]).sum()+(Dt[x]*w[k]*Ot[k]).sum() for x, k in fr)
        assert abs(lhs-rhs) < 1e-9*max(1, abs(lhs)); cnt += 1
    return Tend, cnt

if __name__ == '__main__':
    for n in (60, 100, 140):
        q = math.ceil(math.sqrt(2.6*n))
        for seed in range(6):
            for style in (0, 1):
                print(n, q, 'seed', seed, 'style', style, 'turns, checks:', *check(n, q, 5, seed, style))
    print('all assertions hold')
