module

public import TriangleGame.Row.Kind
public import TriangleGame.GroupModel.Check

/-!
# The checker for `KindBound`

A program with rational numbers that the Lean kernel can run. A certificate is a subdivision of the set of the
`(p, q, f, g)` into boxes, with two numbers `w`, `w'` for each box. The upper bound for a box is a sum of two halves
of the same form; the first one depends on `(q, f)` only, the second one on `(p, g)` only. Nothing is claimed here,
the meaning of the program is proved in `CertSound.lean`. An interval `[a, ∞)` is written with `none`.
-/

@[expose] public section

namespace TriangleGame.Row.Cert

open GroupModel.Chk (lnl)

/-- Lower bound for `ln (1 / x)`, `0 < x ≤ 1`. -/
def lnLo (x : ℚ) : ℚ := (lnl x.den x.num.toNat : ℚ) / 1000000000000

/-- Upper bound for `ln (1 / x)`, `0 < x ≤ 1`, if `n = 2 ^ e` is large enough. -/
def lnHi' (x : ℚ) (e : ℕ) : ℚ :=
  if x.den ≤ x.num.toNat * 2 ^ e then
    e * (6931471808 / 10000000000) - (lnl (x.num.toNat * 2 ^ e) x.den : ℚ) / 1000000000000
  else 1 / x

/-- Upper bound for `ln (1 / x)`, `0 < x ≤ 1`. -/
def lnHi (x : ℚ) : ℚ := if x = 1 then 0 else lnHi' x (Nat.log2 (x.den / x.num.toNat) + 1)

/-- `x` if it is in `(0, 1]`, otherwise `1`. -/
def cut (x : ℚ) : ℚ := if 0 < x ∧ x ≤ 1 then x else 1

/-- Upper bound for `rest + (w + α) f`, from the tangents of the logarithm at `a` and `b`, with the number `s`
for the term `(z U - 7 z²)⁺`. -/
def restVal (r : Side) (w q s a b : ℚ) : ℚ :=
  r.al + 7 * r.z * s - (r.l + s) * (1 + lnLo a) - r.ga * q * (1 + lnLo b)
    + max 0 (max (r.ga * q / b - r.al1) (r.ga * q / b + (r.l + s) / a + w))

/-- `restVal` with good choices of `s`, `a`, `b`; `ez` is about `exp (- 7 z)`. -/
def restSup (r : Side) (ez w q : ℚ) : ℚ :=
  let Q := r.ga * q
  let Y := min 1 (Q / r.al1)
  let s := max 0 (min ((if ez ≤ Y then -(w + r.al1) * ez else -w * ez - Q) - r.l) (r.om * r.z))
  let c := r.l + s
  let X := c / -(w + r.al1)
  let Z := if w < 0 then min 1 ((c + Q) / -w) else 1
  if w + r.al1 < 0 ∧ X ≤ Y then restVal r w q s (cut X) (cut Y) else restVal r w q s (cut Z) (cut Z)

/-- Plays with `ρ = 1 - t`: upper bound for `(1 - t) (κ t - 2 w)`. -/
def typeA (k w : ℚ) : ℚ :=
  if k ≤ 2 * w then 0 else if 2 * w ≤ -k then -2 * w else (k - 2 * w) ^ 2 / (4 * k)

/-- Plays with `ρ = h(t)`: upper bound for `(1 - t) (2 e + (κ - w - e) t)`. -/
def typeB (k w e : ℚ) : ℚ :=
  if k - w - e ≤ 2 * e then 2 * e else (k - w + e) ^ 2 / (4 * (k - w - e))

/-- Upper bound for `2 ρ T - 2 ρ w` over all plays, at an end `f` of an interval, with the tangent of
`f ln (1 / f)` at `c`; `lam` is an upper bound for `ln (1 / c)`. -/
def playVal (r : Side) (w f c lam : ℚ) : ℚ :=
  r.ga * (c + f * (lam - 1)) - (1 - f) + max (typeA (r.K - r.al) w) (typeB (r.K - r.al) w (r.al1 * (1 - f)))

/-- One end `q` of the interval of densities. -/
def endVal (r o : Side) (ez w w' q f₁ f₂ c : ℚ) : ℚ :=
  let lam := lnHi c
  restSup r ez w q + max (q * playVal o w' f₁ c lam - (w + r.al) * f₁) (q * playVal o w' f₂ c lam - (w + r.al) * f₂)

/-- The half of the bound with the terms `rest` of the row `r` and the plays of the other row `o`. -/
def halfVal (r o : Side) (ez w w' q₁ : ℚ) (q₂ : Option ℚ) (f₁ f₂ c₁ c₂ : ℚ) : ℚ :=
  match q₂ with
  | none => endVal r o ez w w' q₁ f₁ f₂ c₁
  | some q₂ => max (endVal r o ez w w' q₁ f₁ f₂ c₁) (endVal r o ez w w' q₂ f₁ f₂ c₂)

/-- The condition for unbounded intervals. -/
def slopeOk (o : Side) (w' : ℚ) (q₂ : Option ℚ) (f₁ f₂ c₂ : ℚ) : Bool :=
  match q₂ with
  | none => playVal o w' f₁ c₂ (lnHi c₂) ≤ 0 && playVal o w' f₂ c₂ (lnHi c₂) ≤ 0
  | some _ => true

/-- A subdivision. A leaf contains `w + α` and `w' + α'` in the unit `10⁻⁹` and the points of the tangents of
`f ln (1 / f)` in the unit `10⁻¹⁸`. The other nodes cut `p`, `q`, `f` or `g` at `m / 2 ^ 20`. -/
inductive Tr
  | lf (w w' c₁ c₂ d₁ d₂ : ℕ) : Tr
  | sp (m : ℕ) (l r : Tr) : Tr
  | sq (m : ℕ) (l r : Tr) : Tr
  | sf (m : ℕ) (l r : Tr) : Tr
  | sg (m : ℕ) (l r : Tr) : Tr

/-- A point of a tangent. -/
def pt (c : ℕ) : ℚ := cut ((c : ℚ) / 1000000000000000000)

/-- The check of one box. -/
def leafOk (L : Line) (ea eb w w' c₁ c₂ d₁ d₂ : ℚ) (p₁ : ℚ) (p₂ : Option ℚ) (q₁ : ℚ) (q₂ : Option ℚ)
    (f₁ f₂ g₁ g₂ : ℚ) : Bool :=
  decide (0 ≤ p₁ ∧ 0 ≤ q₁ ∧ 0 ≤ f₁ ∧ f₂ ≤ 1 ∧ 0 ≤ g₁ ∧ g₂ ≤ 1) &&
    slopeOk L.b w' q₂ f₁ f₂ c₂ && slopeOk L.a w p₂ g₁ g₂ d₂ &&
    decide (halfVal L.a L.b ea w w' q₁ q₂ f₁ f₂ c₁ c₂ + halfVal L.b L.a eb w' w p₁ p₂ g₁ g₂ d₁ d₂ ≤ L.y0)

/-- The check of a subdivision of a box. -/
def Tr.ok (L : Line) (ea eb : ℚ) : Tr → ℚ → Option ℚ → ℚ → Option ℚ → ℚ → ℚ → ℚ → ℚ → Bool
  | .lf w w' c₁ c₂ d₁ d₂, p₁, p₂, q₁, q₂, f₁, f₂, g₁, g₂ =>
      leafOk L ea eb ((w : ℚ) / 1000000000 - L.a.al) ((w' : ℚ) / 1000000000 - L.b.al) (pt c₁) (pt c₂) (pt d₁) (pt d₂)
        p₁ p₂ q₁ q₂ f₁ f₂ g₁ g₂
  | .sp m l r, p₁, p₂, q₁, q₂, f₁, f₂, g₁, g₂ =>
      l.ok L ea eb p₁ (some ((m : ℚ) / 1048576)) q₁ q₂ f₁ f₂ g₁ g₂ && r.ok L ea eb ((m : ℚ) / 1048576) p₂ q₁ q₂ f₁ f₂ g₁ g₂
  | .sq m l r, p₁, p₂, q₁, q₂, f₁, f₂, g₁, g₂ =>
      l.ok L ea eb p₁ p₂ q₁ (some ((m : ℚ) / 1048576)) f₁ f₂ g₁ g₂ && r.ok L ea eb p₁ p₂ ((m : ℚ) / 1048576) q₂ f₁ f₂ g₁ g₂
  | .sf m l r, p₁, p₂, q₁, q₂, f₁, f₂, g₁, g₂ =>
      l.ok L ea eb p₁ p₂ q₁ q₂ f₁ ((m : ℚ) / 1048576) g₁ g₂ && r.ok L ea eb p₁ p₂ q₁ q₂ ((m : ℚ) / 1048576) f₂ g₁ g₂
  | .sg m l r, p₁, p₂, q₁, q₂, f₁, f₂, g₁, g₂ =>
      l.ok L ea eb p₁ p₂ q₁ q₂ f₁ f₂ g₁ ((m : ℚ) / 1048576) && r.ok L ea eb p₁ p₂ q₁ q₂ f₁ f₂ ((m : ℚ) / 1048576) g₂

/-- The check of a line; `ea`, `eb` are about `exp (- 7 z)` in the unit `10⁻⁹`. -/
def lineOk (L : Line) (ea eb : ℕ) (t : Tr) : Bool :=
  t.ok L ((ea : ℚ) / 1000000000) ((eb : ℚ) / 1000000000) 0 none 0 none 0 1 0 1

end TriangleGame.Row.Cert
