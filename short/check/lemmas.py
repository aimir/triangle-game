# Tests Lemma 3 and Lemma 4 of short.tex on random points (floating point; this is not a proof).
# Lemma 4 is tested in the form Lambda(nu) > Y with Lambda(nu) = L(nu) - nu, Y = z(1-KR(1-y)) - nu, which avoids cancellation.
import numpy as np
rng = np.random.default_rng(1)
n = 3_000_000

def power(*p):                       # random numbers in [0,1] that also come close to 0 and 1
    x = rng.random(n) ** rng.choice(p, n)
    return np.where(rng.random(n) < .2, 1 - x, x)

D = rng.random(n); z = D * power(.2, 1, 3); Q = z * power(.2, 1, 3)
O = (D - z) * power(.2, 1, 3); X = z * power(.2, 1, 3)
R = np.sqrt((D - Q) * (D + Q)); Om = D - (z + Q) / 2
l = np.sqrt(O * O + 2 * z * O + np.maximum((X - Q) * (X + Q), 0))
print("Lemma 3: min of (left - right)/D: %.3g" % np.min((l - R / Om * (O + (X - Q) / 2)) / D))

def gap(t, z, Q, y, k):
    D = 1 - t; K = 1 + k; k2 = k * (2 + k)          # k2 = K^2 - 1
    R = np.sqrt((D - Q) * (D + Q)); e = Q * Q / (D + R); s = (z + Q) / 2; Om = D - s
    nu = z * t + K * K * Q * Q / 2 - k2 * z * z / 2 + y * z * Om
    Y = (1 - y) * z * (e - k * R) + k2 * z * z / 2 - K * K * Q * Q / 2 + y * z * s
    p = 2 * nu
    lam = np.where(p < 1e-3, p * p / 4 + p ** 3 / 6 + p ** 4 / 8, -.5 * np.log1p(-np.minimum(p, 1 - 1e-15)) - nu)
    return lam - Y

for name, lo, hi, kf in [("0 < t <= 1/5, K = 1+t/8", 0, .2, lambda t: t / 8), ("1/5 <= t < 1, K = 1    ", .2, 1, lambda t: 0 * t),
                         ("0 < t < 1,    K = 1+t/8", 0, 1, lambda t: t / 8)]:
    t = np.clip(lo + (hi - lo) * power(1, 2, 4), max(lo, 1e-4), min(hi, 1 - 1e-4)); D = 1 - t
    z = D * np.maximum(power(.1, 1, 3), 1e-4); Q = z * power(.1, 1, 3); Om = D - (z + Q) / 2
    y = np.minimum(1, t * t / np.maximum(2 * z * Om, 1e-300)) * np.where(rng.random(n) < .3, 1, power(.1, 1, 4))
    g = gap(t, z, Q, y, kf(t)) / (z * t * np.minimum(z, t) * D); i = np.argmin(g)
    print("Lemma 4, %s: min of (left - right)/(z t min(z,t) D): %.4f at t=%.4f z/D=%.4f Q/z=%.4f y=%.4f" % (name, g[i], t[i], z[i] / D[i], Q[i] / z[i], y[i]))
