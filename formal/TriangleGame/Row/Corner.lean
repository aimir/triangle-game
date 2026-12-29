module

public import TriangleGame.Row.Defs
public import Mathlib.Tactic.Linarith

/-!
# The numbers in Lemma `A:cor`

`w = 1 - x`, `P = ⟨p, f'⟩`, `Q = ⟨p', f⟩`, `Δ` is the waste of the row `a`, and `Z` bounds the forced claims.
-/

@[expose] public section

namespace TriangleGame.Row

/-- The Cauchy-Schwarz inequality for two terms. -/
theorem add_sq_le {A Q a b W Δ : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : A ^ 2 ≤ a * Δ)
    (h2 : Q ^ 2 ≤ b * (W - Δ)) : (A + Q) ^ 2 ≤ (a + b) * W := by
  have h3 : 0 ≤ (b * A - a * Q) ^ 2 := sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h1 (mul_pos hb (add_pos ha hb)).le
  have h5 := mul_le_mul_of_nonneg_left h2 (mul_pos ha (add_pos ha hb)).le
  have h6 : a * b * (A + Q) ^ 2 ≤ a * b * ((a + b) * W) := by linarith
  exact le_of_mul_le_mul_left h6 (mul_pos ha hb)

/-- The three cases in the proof of Lemma `A:cor`. -/
theorem corner_num {w y P Q Z Δ : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y) (hΔ : 0 ≤ Δ) (hΔw : Δ ≤ w ^ 2)
    (hxy : (w ≤ 1 / 100 ∧ y ≤ 1 / 100) ∨ (y ≤ 9 / 10 ∧ w ≤ y / 10)) (hP : P ≤ 1 - w) (hQ : Q ≤ y)
    (hZ : Z ^ 2 ≤ 28 * (2 * y - y ^ 2) * Δ)
    (h : 2 * y - y ^ 2 - (w ^ 2 - Δ) - Z ≤ 2 * (1 - w - P))
    (hQ2 : 1 / 2 * (1 - 2 / 3 * y) * Q ^ 2 ≤ w ^ 2 - Δ) :
    max (hfun (1 - w)) (hfun y) + min (w ^ 2 / 2) (w / 50) ≤ 1 - (P + Q) := by
  have hx : hfun (1 - w) = w * (1 - w) / 2 := by unfold hfun; ring
  have hy' : hfun y = y * (1 - y) / 2 := rfl
  have m1 := min_le_left (w ^ 2 / 2) (w / 50)
  have m2 := min_le_right (w ^ 2 / 2) (w / 50)
  have hyΔ := mul_nonneg hy hΔ
  have hyyΔ := mul_nonneg (sq_nonneg y) hΔ
  have hw1 : w ≤ 1 / 10 := by rcases hxy with h | h <;> linarith [h.1, h.2]
  have hy1 : y ≤ 9 / 10 := by rcases hxy with h | h <;> linarith [h.1, h.2]
  have hww : w ^ 2 ≤ w / 10 := by nlinarith
  suffices H : w * (1 - w) / 2 + min (w ^ 2 / 2) (w / 50) ≤ 1 - (P + Q) ∧
      y * (1 - y) / 2 + min (w ^ 2 / 2) (w / 50) ≤ 1 - (P + Q) by
    rw [hx, hy']
    rcases max_cases (w * (1 - w) / 2) (y * (1 - y) / 2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    exacts [H.1, H.2]
  rcases le_or_gt y (w / 2) with c1 | c1
  · constructor <;> nlinarith
  have hy0 : 0 < y := by linarith
  rcases le_or_gt y w with c2 | c2
  · have hw2 : w ≤ 1 / 100 := by rcases hxy with h | h <;> linarith [h.1, h.2]
    have h1 : Z ≤ 3 / 4 * w := by
      refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
      have : y * Δ ≤ 1 / 100 * w ^ 2 := mul_le_mul (c2.trans hw2) hΔw hΔ (by norm_num)
      nlinarith
    have hww : w ^ 2 ≤ w / 100 := by nlinarith
    have hyy : y ^ 2 ≤ w ^ 2 := by nlinarith
    constructor <;> nlinarith
  have hA : (Z / 2) ^ 2 ≤ 14 * y * Δ := by nlinarith
  have hyw : w * (1 - w) ≤ y * (1 - y) := by nlinarith
  rcases hxy with hh | hh
  · have h1 : (Z / 2 + Q) ^ 2 ≤ (14 / 100 + 2014 / 1000) * w ^ 2 := by
      refine add_sq_le (Δ := Δ) (by norm_num) (by norm_num) ?_ ?_
      · have := mul_le_mul_of_nonneg_right hh.2 hΔ
        linarith
      · have := mul_le_mul_of_nonneg_right hh.2 (sq_nonneg Q)
        linarith
    have h2 : Z / 2 + Q ≤ 1468 / 1000 * w := by
      refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
      linarith [sq_nonneg w]
    have hww : w ^ 2 ≤ w / 100 := by nlinarith
    constructor <;> linarith
  · have h1 : (Z / 2 + Q) ^ 2 ≤ (126 / 10 + 5) * w ^ 2 := by
      refine add_sq_le (Δ := Δ) (by norm_num) (by norm_num) ?_ ?_
      · have := mul_le_mul_of_nonneg_right hh.1 hΔ
        linarith
      · have := mul_le_mul_of_nonneg_right hh.1 (sq_nonneg Q)
        linarith
    have h2 : Z / 2 + Q ≤ 42 / 10 * w := by
      refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
      linarith [sq_nonneg w]
    constructor <;> linarith

end TriangleGame.Row
