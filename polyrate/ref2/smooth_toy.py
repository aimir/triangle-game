"""Toy test of the smoothing lemma for one row (Lemma B:smooth(b)) and of the use of the self-tests.

Points y = 0..n-1 of mass 1/n.  A row is v = (D^{ij}/C0 (i,j<=R1), H^i (i<=R1)), partner rows u are fixed.
Iteration of the lemma: start at the element of K of least norm, while some test theta (a fixed test from H_u,
or a self-test made from the current v) has |mean((w-v)_a theta)| > eps, add +-eps*theta and project on K.
(1) steps: is the number of steps <= m/eps^2, also if the adversary picks w and the order of the tests?
    How much does the violation set P^i_v move?
(2) use: true rows that satisfy (R2) on average; size of P^i_v with and without the self-tests.
    For random rows the violation sets come out empty with and without self-tests, so this part says little.
(3) use, a row built against the lemma: the partners' rows are Walsh functions theta_k; H = 1/2 + a*sum theta_k, a = 5*eps,
    and D = (1-H)/(beta*rho), whose coefficients (in units of C0) the tests (1+theta_k)/2 do not see.  So e = 0 for the true row at every point,
    but the fixed tests see H and not D, and the smooth row violates (R2) on a large set unless the self-tests are used.
Usage: python3 smooth_toy.py [3]   (3: only part 3)
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "2"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
import sys
import numpy as np
C0, BETA, ETA, R1 = 2.0, 2.2, 0.1, 3
M = R1*R1 + R1

def hbar(x): x = np.minimum(x, 0.9); return 0.5*x*(1-x)

def proj_simplexcap(D):                      # columns: D>=0, sum<=1 (in units of C0), entries<=1
    X = np.clip(D, 0, 1); bad = X.sum(0) > 1
    if bad.any():
        A = D[:, bad]; s = -np.sort(-A, axis=0); cs = np.cumsum(s, 0) - 1
        k = np.arange(1, A.shape[0]+1)[:, None]; r = (s - cs/k > 0).sum(0)
        X[:, bad] = np.maximum(A - cs[r-1, np.arange(A.shape[1])]/r, 0)
    return X

def proj_mono(H):                            # nonincreasing in i, values in [0,1]
    H = H.copy(); k = H.shape[0]             # isotonic regression by the min-max formula (k is tiny)
    c = np.vstack([np.zeros(H.shape[1]), np.cumsum(H, 0)]); out = np.empty_like(H)
    for i in range(k):
        out[i] = np.min([np.max([(c[b]-c[a])/(b-a) for b in range(i+1, k+1)], 0) for a in range(i+1)], 0)
    return np.clip(out, 0, 1)

def project(v, cap, mask):
    D, H = v[:R1*R1].copy(), proj_mono(v[R1*R1:]); n = D.shape[1]
    p = np.zeros_like(D); q = [np.zeros_like(D) for _ in range(R1)]
    for _ in range(60):                      # Dykstra
        X = proj_simplexcap(np.where(mask, D + p, 0)); X = np.where(mask, X, 0); p = D + p - X; D0 = D; D = X
        for i in range(R1):
            Y = D + q[i]; s = Y[i*R1:(i+1)*R1].sum()/n
            Z = Y.copy()
            if s > cap: Z[i*R1:(i+1)*R1] -= (s-cap)/R1
            q[i] = Y - Z; D = Z
        if np.abs(D-D0).max() < 1e-10: break
    return np.vstack([np.clip(np.where(mask, D, 0), 0, 1), H])

class Partner:
    def __init__(s, n, rng, kind):
        s.n = n
        if kind == "noise":
            s.D = rng.random((R1*R1, n, n)) * (rng.random((R1*R1, n, n)) < .3); s.D /= np.maximum(s.D.sum(0), 1)
            s.H = -np.sort(-(rng.random((R1, n, n)) < .6).astype(float), axis=0)
        else:                                # bipartite 0/1 structure
            a = rng.integers(0, 4, n); blk = rng.random((R1*R1, 4, 4)); blk /= np.maximum(blk.sum(0), 1)
            s.D = blk[:, a][:, :, a]; hb = -np.sort(-(rng.random((R1, 4, 4)) < .6).astype(float), axis=0); s.H = hb[:, a][:, :, a]
        s.D = s.D.reshape(R1, R1, n, n)      # D[i,j,y,z]/C0, i = cell of the first vertex
        s.Dc = np.cumsum(s.D.sum(1), 0)      # D^{<=j}(y,z)/C0
        rows = [np.ones((1, n))] + [s.H[j] for j in range(R1)] + [s.Dc[j] for j in range(R1)] + [s.Dc[j].T for j in range(R1)]
        s.tests = np.vstack(rows)

    def quant(s, v, mu):
        n = s.n; D = v[:R1*R1].reshape(R1, R1, n); H = v[R1*R1:]; Dle = np.cumsum(D.sum(1), 0)
        S = np.empty((R1, R1, n)); U = np.zeros((R1, n))
        for i in range(R1):
            for j in range(R1):
                S[i, j] = C0*(s.H[j] @ Dle[i] + s.Dc[j] @ H[i])/n
                if j: U[i] += C0*C0*(s.Dc[j-1].T @ D[i, j])/n
        lam = C0*Dle.mean(1); rho = np.clip(np.maximum(1-S, np.maximum(hbar(lam), ETA)[:, None, None]), ETA, 1)
        e = H - 1 + BETA*np.cumsum((rho*C0*D).sum(1) + H*U, 0)
        q = np.array([C0*C0*(s.Dc[i] @ Dle[i])/n for i in range(R1)])
        return rho, U, e, e > mu, H > np.exp(-BETA*q)

    def selftests(s, v, mu):
        rho, U, e, P, Ph = s.quant(v, mu); T = []
        for i in range(R1):
            T.append(P[i].astype(float)); T.append(Ph[i].astype(float))
            for k in range(R1):
                T.append(P[i]*U[k]/C0**2)
                for j in range(R1): T.append(P[i]*rho[k, j])
        return np.array(T), P

def smooth(w, part, eps, mu, cap, mask, order="max", selft=True, maxit=5000):
    n = part.n; v = project(np.zeros_like(w), cap, mask); d = ((w-v)**2).sum()/n; d0 = d; steps = selfsteps = 0; moved = []; Pold = None; incr = -np.inf
    while steps < maxit:
        T, P = part.selftests(v, mu)
        if Pold is not None: moved.append((P ^ Pold).mean())
        Pold = P
        A = (w-v) @ part.tests.T/n; B = (w-v) @ T.T/n if selft else np.zeros((M, 1))
        ia, ib = np.unravel_index(np.abs(A).argmax(), A.shape), np.unravel_index(np.abs(B).argmax(), B.shape)
        if order == "self" and abs(B[ib]) > eps:             # adversary: weakest violated self-test first
            c = np.where(np.abs(B) > eps, np.abs(B), 9); ib = np.unravel_index(c.argmin(), c.shape); use = "s"
        elif max(abs(A[ia]), abs(B[ib])) <= eps: break
        else: use = "s" if abs(B[ib]) > abs(A[ia]) else "f"
        v = v.copy()
        if use == "s": v[ib[0]] += eps*np.sign(B[ib])*T[ib[1]]; selfsteps += 1
        else: v[ia[0]] += eps*np.sign(A[ia])*part.tests[ia[1]]
        v = project(v, cap, mask); dn = ((w-v)**2).sum()/n
        incr = max(incr, dn-d+eps**2); d = dn; steps += 1
    return v, steps, selfsteps, (max(moved) if moved else 0), incr, d0

def random_w(n, rng, cap, mask, p=None):
    D = np.zeros((R1*R1, n)); c = rng.integers(0, R1*R1+4, n)
    for y in range(n):
        if c[y] < R1*R1 and mask[c[y], y]: D[c[y], y] = 1
    H = -np.sort(-(rng.random((R1, n)) < (.5 if p is None else p)).astype(float), axis=0)
    return project(np.vstack([D, H]), cap, mask)

def true_row(part, rng, n):
    """A 0/1 row that satisfies (R2) with equality on average: free claims with probability beta*rho*d, D = 1/(beta rho)
    at a claim, hits with probability beta*U (per open pair), everything built cell by cell."""
    d = rng.random((R1, R1, n))*.12*(rng.random((R1, R1, n)) < .7); D = np.zeros((R1*R1, n)); H = np.ones((R1, n)); op = np.ones(n, bool)
    for i in range(R1):
        v = np.vstack([D, H]); rho, U, *_ = part.quant(v, 1.)
        for j in range(R1):
            pr = np.clip(BETA*rho[i, j]*d[i, j]*3, 0, 1); hit = op & (rng.random(n) < pr)
            D[i*R1+j, hit] = np.minimum(1/(BETA*rho[i, j][hit])/C0, 1); op &= ~hit
        v = np.vstack([D, H]); U = part.quant(v, 1.)[1]
        op &= ~(rng.random(n) < np.clip(BETA*U[i], 0, 1)); H[i:] = op
    return np.vstack([D, H])

def part3():
    print("(3) row built against the lemma; e = 0 at every point for the true row; mu = 0.04; mass of P^i_v (largest over i)")
    n, mu = 512, .04; X = np.arange(n); par = np.array([bin(i).count("1") & 1 for i in range(n)])
    for K in (9, 16, 36, 64, 144):
        eps = .09/K**.5
        th = np.array([1-2*par[X & (5*k+3) % n] for k in range(K)]); rng = np.random.default_rng(1)
        part = Partner(n, rng, "blocks"); part.D[:] = 0; part.D[0, 0] = .15; part.Dc = np.cumsum(part.D.sum(1), 0)
        for j in range(R1): part.H[j] = (1+th[X % K])/2
        part.tests = np.vstack([np.ones((1, n))] + [part.H[j][:K] for j in range(R1)] + [part.Dc[j][:1] for j in range(R1)])
        H1 = np.clip(.5 + 5*(eps/2)*th.sum(0), 0, 1); w = np.zeros((M, n)); w[R1*R1:] = H1
        for _ in range(200):
            rho = part.quant(w, mu)[0]; w[0] = np.minimum((1-H1)/(BETA*rho[0, 0])/C0, 1)
        e = part.quant(w, mu)[2]; res = []
        for st in (True, False):
            v, steps, selfs, mv, inc, _ = smooth(w, part, eps/2, mu, 10., np.ones((R1*R1, n), bool), "max", st)
            rho, U, ev, P, _ = part.quant(v, mu); res += [P.mean(1).max(), steps, max((ev[i]*P[i]).mean() for i in range(R1))]
        print(f"  K={K:3d} eps={eps/2:.3f}: max|e| true row {np.abs(e).max():.1e};  with self-tests |P|/n {res[0]:.3f} ({res[1]} steps, bound {M/(eps/2)**2:.0f}), mean e*1_P {res[2]:.4f};  without |P|/n {res[3]:.3f} ({res[4]} steps), mean e*1_P {res[5]:.4f}", flush=True)

if __name__ == "__main__":
    rng = np.random.default_rng(5)
    if sys.argv[1:] == ["3"]: part3(); sys.exit()
    print("(1) number of steps against the bound m/eps^2; 'excess' = max over steps of (energy change + eps^2), must be <= 0")
    n = 40; cap = 3/R1
    for kind in ("noise", "blocks"):
        part = Partner(n, rng, kind); mask = rng.random((R1*R1, n)) < .8
        for eps in (.1, .05):
            for order in ("max", "self"):
                best = None; bestw = None
                for tr in range(12):
                    w = random_w(n, rng, cap, mask, rng.random()); r = smooth(w, part, eps, .05, cap, mask, order)
                    if best is None or r[1] > best[1]: best, bestw = r, w
                for tr in range(60):         # hill climbing over the row w
                    w = bestw.copy(); ys = rng.integers(0, n, 4); w[:, ys] = random_w(n, rng, cap, mask, rng.random())[:, ys]
                    w = project(w, cap, mask); r = smooth(w, part, eps, .05, cap, mask, order)
                    if r[1] > best[1]: best, bestw = r, w
                print(f"  {kind:6s} eps={eps:4.2f} order={order:4s}: worst steps {best[1]:4d} (self-tests {best[2]:4d})  start energy/eps^2 {best[5]/eps**2:7.0f}  bound m/eps^2 {M/eps**2:6.0f}  largest move of P in one step {best[3]:.2f}  excess {best[4]:+.1e}", flush=True)
    print("(2) mass of the violation set P^i_v (largest over i), true 0/1 rows with (R2) on average; eps = 0.04, mu = 0.06, n grows")
    eps, mu = .04, .06
    for kind in ("noise", "blocks"):
        for n in (125, 250, 500, 1000):
            part = Partner(n, rng, kind); mask = np.ones((R1*R1, n), bool); out = {True: [], False: []}; tr_e = []; es = []; st_ = []
            for tr in range(4):
                w = true_row(part, rng, n)
                for st in (True, False):
                    v, s, *_ = smooth(w, part, eps, mu, 10., mask, "max", st)
                    T, P = part.selftests(v, mu); out[st].append(P.mean(1).max())
                    if st:
                        rho, U, e, _, _ = part.quant(v, mu); D = w[:R1*R1].reshape(R1, R1, n); H = w[R1*R1:]
                        et = H - 1 + BETA*np.cumsum((rho*C0*D).sum(1) + H*U, 0); st_.append(s)
                        tr_e.append(max((et[i]*P[i]).mean() for i in range(R1))); es.append(max((e[i]*P[i]).mean() for i in range(R1)))
            print(f"  {kind:6s} n={n:4d} 1/sqrt(n)={n**-.5:.3f}: steps {np.mean(st_):4.0f}  |P|/n with self-tests {np.mean(out[True]):.3f}, without {np.mean(out[False]):.3f};  mean of e*1_P: smooth row {np.mean(es):+.4f}, true row {np.mean(tr_e):+.4f}", flush=True)
    part3()
