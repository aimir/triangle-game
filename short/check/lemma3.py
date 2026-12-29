# Tests Lemma 3 of short.tex on random points (floating point; this is not a proof). For Lemma 4 see ../lemma4/.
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
