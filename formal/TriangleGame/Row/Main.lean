module

public import TriangleGame.Row.Facts
public import TriangleGame.Row.Cert
public import TriangleGame.Row.SumOne

/-!
# Adding up the four facts, and the theorem on two rows
-/

@[expose] public section

open MeasureTheory Set

namespace TriangleGame.Row

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

namespace SumUp

theorem D_nonneg {m : Ω → ℝ} (hm : ∀ ω, 0 < m ω) {r : Row Ω} (hr : r.Valid hfun m) (ω : Ω) :
    0 ≤ r.D m r.x ω :=
  div_nonneg (intervalIntegral.integral_nonneg hr.x_nonneg fun s _ => by split_ifs <;> simp) (hm ω).le

/-- `f ≤ f + ε ≤ 1`. -/
theorem le_fn {m : Ω → ℝ} (hm : ∀ ω, 0 < m ω) {r : Row Ω} (hr : r.Valid hfun m) (ω : Ω) :
    r.H r.x ω ≤ r.fn m ω ∧ r.fn m ω ≤ 1 := by
  have hx : r.x ∈ Icc 0 r.x := ⟨hr.x_nonneg, le_rfl⟩
  have h1 := hr.r2 r.x hx ω
  have h2 := cl_mono hr hr.nice_th (Nice.const 1) th_le_one hx ω
  rw [cl_one] at h2
  have h3 := free_nonneg hm hr hx ω
  have h4 := cl_nonneg hr (th_nonneg (m := m) (r := r)) hx ω
  constructor <;> simp only [fn] <;> linarith

/-- The hypothesis (R4) as it is used in the sum. -/
theorem coupling' {m : Ω → ℝ} {a b : Row Ω} (hb : b.Valid hfun m) (hc : Closes m a b) :
    ∀ t ∈ Ico 0 a.x, b.H b.x (a.k t) * (2 * ip m (b.D m b.x) (a.E t)) ≤
      Real.negMulLog (b.H b.x (a.k t)) := fun _ ht => coupling hb hc ht

/-- The trivial bound: every pair is a threat for at most the plays of one row. -/
theorem S_le_add {m : Ω → ℝ} (hm : ∀ ω, 0 < m ω) {a b : Row Ω} (ha : a.Valid hfun m)
    (hb : b.Valid hfun m) : S m a b ≤ a.x + b.x := by
  have key : ∀ {a b : Row Ω}, a.Valid hfun m → b.Valid hfun m →
      ip m (a.D m a.x) (b.H b.x) ≤ a.x := fun {a b} ha hb => by
    refine le_trans ?_ (mean_D hm ha a.x).le
    exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (D_nonneg hm ha ω) (hb.H_le_one b.x ω)) (hm ω).le
  exact add_le_add (key ha hb) (key hb ha)

theorem S_comm (m : Ω → ℝ) (a b : Row Ω) : S m a b = S m b a := add_comm _ _

/-- Fact 1 gives room: a row with free pairs is not played to its end. -/
theorem le_one_sub_x {m : Ω → ℝ} (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) {r : Row Ω}
    (hr : r.Valid hfun m) {ζ : ℝ} (h : ζ ^ 2 ≤ mean m (r.H r.x)) : ζ ≤ 1 - r.x := by
  have h2 := area hm h1 hr
  have h3 := waste_nonneg hm hr
  exact le_of_sq_le_sq (by linarith) (by linarith [hr.x_le_one])

end SumUp

/-- Proposition `A:cert` (a): every line of multipliers with `KindBound` bounds the threats. -/
theorem S_le_of_kindBound {m : Ω → ℝ} (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) {a b : Row Ω}
    (ha : a.IsRow hfun m) (hb : b.IsRow hfun m) (hab : Closes m a b) (hba : Closes m b a)
    (L : Line) (hL : KindBound L) (ca : L.a.Cond) (cb : L.b.Cond) :
    S m a b ≤ L.y0 + L.a.Phi a.x + L.b.Phi b.x := by
  have va := ha.toValid
  have vb := hb.toValid
  obtain ⟨U, V, hUV, HA⟩ := SumUp.sum_one_side hm h1 ha (SumUp.D_nonneg hm vb) (vb.H_nonneg b.x)
    (fun ω => (SumUp.le_fn hm vb ω).1) (fun ω => (SumUp.le_fn hm vb ω).2) (SumUp.coupling' vb hab) ca
  obtain ⟨U', V', hUV', HB⟩ := SumUp.sum_one_side hm h1 hb (SumUp.D_nonneg hm va) (va.H_nonneg a.x)
    (fun ω => (SumUp.le_fn hm va ω).1) (fun ω => (SumUp.le_fn hm va ω).2) (SumUp.coupling' va hba) cb
  choose w w' s s' hw hw' hsum using fun ω => hL (a.D m a.x ω) (b.D m b.x ω) (a.fn m ω) (b.fn m ω)
    (SumUp.D_nonneg hm va ω) (SumUp.D_nonneg hm vb ω) ((va.H_nonneg a.x ω).trans (SumUp.le_fn hm va ω).1)
    (SumUp.le_fn hm va ω).2 ((vb.H_nonneg b.x ω).trans (SumUp.le_fn hm vb ω).1) (SumUp.le_fn hm vb ω).2
  have h2 := HA w s hw
  have h3 := HB w' s' hw'
  have h4 : ∑ ω, m ω * (L.a.rest (w ω) (b.D m b.x ω) (a.fn m ω) (U ω) (V ω) + a.D m a.x ω * s ω) +
      ∑ ω, m ω * (L.b.rest (w' ω) (a.D m a.x ω) (b.fn m ω) (U' ω) (V' ω) + b.D m b.x ω * s' ω) ≤
      L.y0 := by
    calc _ = ∑ ω, m ω * (L.a.rest (w ω) (b.D m b.x ω) (a.fn m ω) (U ω) (V ω) + a.D m a.x ω * s ω +
          L.b.rest (w' ω) (a.D m a.x ω) (b.fn m ω) (U' ω) (V' ω) + b.D m b.x ω * s' ω) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ ∑ ω, m ω * (L.y0 : ℝ) := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hsum ω (U ω) (V ω) (U' ω) (V' ω) (hUV ω).1 (hUV ω).2.1
            (hUV' ω).1 (hUV' ω).2.1 (hUV ω).2.2 (hUV' ω).2.2) (hm ω).le
      _ = L.y0 := by rw [← Finset.sum_mul, h1, one_mul]
  simp only [S]
  linarith

/-- The theorem on two rows, if `y ≤ x`. -/
theorem rowTheorem_of_le {m : Ω → ℝ} (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) {a b : Row Ω}
    (ha : a.IsRow hfun m) (hb : b.IsRow hfun m) (hab : Closes m a b) (hba : Closes m b a)
    {ζ : ℝ} (hζ : 0 < ζ) (hza : ζ ^ 2 ≤ mean m (a.H a.x)) (hxy : b.x ≤ a.x) :
    max (hfun a.x) (hfun b.x) + min (1 / 100000) (min (ζ ^ 2 / 2) (ζ / 50)) ≤ 1 - S m a b := by
  have hw := SumUp.le_one_sub_x hm h1 ha.toValid hza
  have m1 : min (1 / 100000 : ℝ) (min (ζ ^ 2 / 2) (ζ / 50)) ≤ 1 / 100000 := min_le_left _ _
  have m2 : min (1 / 100000 : ℝ) (min (ζ ^ 2 / 2) (ζ / 50)) ≤ min (ζ ^ 2 / 2) (ζ / 50) :=
    min_le_right _ _
  rcases cover a.x b.x hb.x_nonneg hxy ha.x_le_one with h | h | h | ⟨L, hL, h⟩
  · have h2 := corner hm h1 ha hb h
    have h3 : min (ζ ^ 2 / 2) (ζ / 50) ≤ min ((1 - a.x) ^ 2 / 2) ((1 - a.x) / 50) :=
      min_le_min (by nlinarith) (by linarith)
    linarith
  · linarith [SumUp.S_le_add hm ha.toValid hb.toValid]
  · have h2 := S_le hm h1 ha hb
    have h3 : √6 * ((1 - a.x) + (1 - b.x)) = √6 * (2 - a.x - b.x) := by ring
    linarith
  · obtain ⟨c1, c2⟩ := cond_table L hL
    linarith [S_le_of_kindBound hm h1 ha hb hab hba L (kindBound_table L hL) c1 c2]

/-- Theorem 2 of the text (`A:main`) for finite probability spaces. -/
theorem rowTheorem : RowTheorem hfun := by
  intro ζ hζ
  refine ⟨min (1 / 100000) (min (ζ ^ 2 / 2) (ζ / 50)), by positivity, ?_⟩
  intro Ω _ _ m hm h1 a b ha hb hab hba hza hzb
  rcases le_total b.x a.x with h | h
  · exact rowTheorem_of_le hm h1 ha hb hab hba hζ hza h
  · rw [max_comm, SumUp.S_comm]
    exact rowTheorem_of_le hm h1 hb ha hba hab hζ hzb h

end TriangleGame.Row
