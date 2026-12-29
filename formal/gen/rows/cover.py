"""Writes TriangleGame/Row/CertCover.lean: a subdivision of the square of the levels (x, y) for `cover`, with the bound
that works on each small square. The formulas are those of TriangleGame/Row/CertCoverCheck.lean, in exact arithmetic.

    python3 cover.py [output folder]          (about one second)

Nothing here is trusted: Lean checks the result."""
import os, subprocess, sys
from fractions import Fraction as F
from functools import lru_cache
here = os.path.dirname(os.path.abspath(__file__))
rows = [[F(t) for t in l.split()] for l in
        subprocess.run([sys.executable, os.path.join(here, 'table.py')], capture_output=True, text=True, check=True).stdout.splitlines()]
S6, R6, ONE = F(24494898, 10**7), F(40824828, 10**8), F(99999, 10**5)

@lru_cache(None)
def phi(i, j, x):
    K, om, al, a1, ga, l, z = rows[i][1 + 7 * j:8 + 7 * j]
    return x - al * (2 * x - x**2) + l * (2 * x - x**2 * R6) - (K - al) * (x**2 / 2 - x**3 / 3)

def hmax(a, b):
    return b * (1 - b) / 2 if b <= F(1, 2) else a * (1 - a) / 2 if a >= F(1, 2) else F(1, 8)

def leaf(x, y, e):
    u, v = x + e, y + e
    if u < y:
        return 0
    if (1 - x <= F(1, 100) and v <= F(1, 100)) or (v <= F(9, 10) and 1 - x <= y / 10):
        return 1
    h = max(hmax(x, u), hmax(y, v))
    if u + v + h <= ONE:
        return 2
    if S6 * (2 - x - y) + h <= ONE:
        return 3
    b, i = min((rows[i][0] + max(phi(i, 0, x), phi(i, 0, u)) + max(phi(i, 1, y), phi(i, 1, v)), i) for i in range(len(rows)))
    return 4 + i if b + h <= ONE else None

count = [0, 0]
def tree(x, y, e, d):
    k = leaf(x, y, e)
    if k is not None:
        count[0] += 1
        return '(.lf %d)' % k
    assert d < 20
    count[1] += 1
    e /= 2
    return '(.nd %s)' % ' '.join(tree(x + i * e, y + j * e, e, d + 1) for i, j in ((0, 0), (1, 0), (0, 1), (1, 1)))

t = tree(F(0), F(0), F(1), 0)
print('leaves %d, inner nodes %d' % tuple(count))
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, '../../TriangleGame/Row')
with open(os.path.join(out, 'CertCover.lean'), 'w') as f:
    f.write('''module

public import TriangleGame.Row.CertCoverCheck

/-!
# The bounds cover all pairs of levels

Part (b) of Proposition `A:cert`. The subdivision is written by `gen/rows/cover.py`; the kernel of Lean checks it.
-/

@[expose] public section

set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace TriangleGame.Row

def Cert.squares : Cert.Sq :=
  %s

theorem Cert.squares_ok : Cert.squares.ok 0 0 1 = true := by
  decide +kernel

/-- Part (b) of Proposition `A:cert`: one of the bounds works for every pair of levels that Lemma `A:cor`
does not treat. -/
theorem cover : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 → Corner x y ∨
    x + y ≤ 1 - max (hfun x) (hfun y) - 1 / 100000 ∨
    √6 * (2 - x - y) ≤ 1 - max (hfun x) (hfun y) - 1 / 100000 ∨
    ∃ L ∈ table, L.y0 + L.a.Phi x + L.b.Phi y ≤ 1 - max (hfun x) (hfun y) - 1 / 100000 :=
  fun x y h0 h1 h2 ↦ Cert.squares.sound cond_table Cert.squares_ok (by simp) (by simp)
    (by simpa using h0.trans h1) (by simpa using h2) (by simpa using h0) (by simpa using h1.trans h2) h1 h2

end TriangleGame.Row
''' % t)
