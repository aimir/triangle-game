module

public import TriangleGame.GroupModel.Check
public import TriangleGame.GroupModel.Dual
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Soundness of the checker, first part: logarithms, areas, and the bound `W`
-/

@[expose] public section

namespace TriangleGame.GroupModel.Chk

open Set Filter Topology

/-- The unit of the checker. -/
local notation "U" => (1000000000000 : ℝ)

theorem natDiv_le (a b : ℕ) : ((Nat.div a b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le

/-- One step of Horner's scheme with rounding down. -/
theorem horner_step {c u h : ℕ} {C V H : ℝ} (hc : (c : ℝ) ≤ U * C) (hu : (u : ℝ) ≤ U * V)
    (hh : (h : ℝ) ≤ U * H) (hV : 0 ≤ V) :
    ((Nat.add c (Nat.div (Nat.mul u h) 1000000000000) : ℕ) : ℝ) ≤ U * (C + V * H) := by
  have h1 := natDiv_le (Nat.mul u h) 1000000000000
  have h2 : ((Nat.mul u h : ℕ) : ℝ) = u * h := by simp
  rw [h2] at h1
  have h3 : (u : ℝ) * h ≤ (U * V) * (U * H) :=
    mul_le_mul hu hh (Nat.cast_nonneg _) (by positivity)
  have h4 : ((Nat.add c (Nat.div (Nat.mul u h) 1000000000000) : ℕ) : ℝ)
      = c + (Nat.div (Nat.mul u h) 1000000000000 : ℕ) := by simp
  rw [h4]
  have h5 : (u : ℝ) * h / ((1000000000000 : ℕ) : ℝ) ≤ U * (V * H) := by
    rw [div_le_iff₀ (by norm_num)]; push_cast; linarith
  linarith

theorem lnl_le {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
    (lnl a b : ℝ) ≤ U * Real.log ((a : ℝ) / b) := by
  unfold lnl
  beta_reduce
  set e := Nat.log2 (Nat.div a b) with he
  set d := Nat.mul b (Nat.pow 2 e) with hd
  set t := Nat.div (Nat.mul (Nat.sub a d) 1000000000000) (Nat.add a d) with ht
  set u := Nat.div (Nat.mul t t) 1000000000000 with hu
  have hdiv : Nat.div a b ≠ 0 := (Nat.div_pos hab hb).ne'
  have hpow : Nat.pow 2 e ≤ Nat.div a b := Nat.log2_self_le hdiv
  have hda : d ≤ a := by
    calc d = b * Nat.pow 2 e := rfl
      _ ≤ b * (a / b) := Nat.mul_le_mul_left _ hpow
      _ ≤ a := Nat.mul_div_le a b
  have hd0 : 0 < d := Nat.mul_pos hb (Nat.pow_pos (by norm_num))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdaR : (d : ℝ) ≤ a := by exact_mod_cast hda
  set τ : ℝ := ((a : ℝ) - d) / (a + d) with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (by linarith) (by linarith)
  have hτ1 : τ < 1 := by rw [hτ, div_lt_one (by linarith)]; linarith
  have h1 : (t : ℝ) ≤ U * τ := by
    have := natDiv_le (Nat.mul (Nat.sub a d) 1000000000000) (Nat.add a d)
    have h2 : ((Nat.mul (Nat.sub a d) 1000000000000 : ℕ) : ℝ) = ((a : ℝ) - d) * U := by
      simp [Nat.cast_sub hda]
    have h3 : ((Nat.add a d : ℕ) : ℝ) = a + d := by simp
    rw [h2, h3] at this
    rw [hτ, mul_comm U, div_mul_eq_mul_div]
    exact this
  have h2 : (u : ℝ) ≤ U * τ ^ 2 := by
    have := natDiv_le (Nat.mul t t) 1000000000000
    have h2 : ((Nat.mul t t : ℕ) : ℝ) = t * t := by simp
    rw [h2] at this
    refine this.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have := mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
    push_cast
    linarith
  have hV := sq_nonneg τ
  have s8 : ((58823529411 : ℕ) : ℝ) ≤ U * (1 / 17) := by norm_num
  have s7 := horner_step (c := 66666666666) (C := 1 / 15) (by norm_num) h2 s8 hV
  have s6 := horner_step (c := 76923076923) (C := 1 / 13) (by norm_num) h2 s7 hV
  have s5 := horner_step (c := 90909090909) (C := 1 / 11) (by norm_num) h2 s6 hV
  have s4 := horner_step (c := 111111111111) (C := 1 / 9) (by norm_num) h2 s5 hV
  have s3 := horner_step (c := 142857142857) (C := 1 / 7) (by norm_num) h2 s4 hV
  have s2 := horner_step (c := 200000000000) (C := 1 / 5) (by norm_num) h2 s3 hV
  have s1 := horner_step (c := 333333333333) (C := 1 / 3) (by norm_num) h2 s2 hV
  have s0 := horner_step (c := 1000000000000) (C := 1) (by norm_num) h2 s1 hV
  set h := Nat.add 1000000000000 _ with hh
  have h3 := natDiv_le (Nat.mul (Nat.mul 2 t) h) 1000000000000
  have h4 : ((Nat.mul (Nat.mul 2 t) h : ℕ) : ℝ) = 2 * t * h := by simp
  rw [h4] at h3
  have h5 := mul_le_mul h1 s0 (Nat.cast_nonneg _) (by positivity)
  have hser := Real.sum_range_le_log_div hτ0 hτ1 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hser
  norm_num at hser
  have h6 : (1 + τ) / (1 - τ) = a / d := by
    have e1 : 1 + τ = 2 * a / (a + d) := by rw [hτ]; field_simp; ring
    have e2 : 1 - τ = 2 * d / (a + d) := by rw [hτ]; field_simp; ring
    rw [e1, e2]; field_simp
  rw [h6] at hser
  have h7 : Real.log ((a : ℝ) / b) = Real.log (a / d) + e * Real.log 2 := by
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    have haR : (0 : ℝ) < a := by linarith
    have h8 : (d : ℝ) = b * 2 ^ e := by
      rw [hd]; simp
    rw [Real.log_div haR.ne' hdR.ne', Real.log_div haR.ne' hbR.ne', h8,
      Real.log_mul hbR.ne' (by positivity), Real.log_pow]
    ring
  have h8 := Real.log_two_gt_d9
  have h9 : ((Nat.mul e 693147180300 : ℕ) : ℝ) ≤ U * (e * Real.log 2) := by
    have h10 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h8.le h10
    have h11 : ((Nat.mul e 693147180300 : ℕ) : ℝ) = e * 693147180300 := by simp
    rw [h11]
    norm_num at this ⊢
    linarith
  have h10 : ((Nat.add (Nat.mul e 693147180300)
      (Nat.div (Nat.mul (Nat.mul 2 t) h) 1000000000000) : ℕ) : ℝ)
      = (Nat.mul e 693147180300 : ℕ) + (Nat.div (Nat.mul (Nat.mul 2 t) h) 1000000000000 : ℕ) := by
    simp
  rw [h10, h7]
  have h11 : 2 * (t : ℝ) * h / ((1000000000000 : ℕ) : ℝ) ≤ U * Real.log (a / d) := by
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    nlinarith
  linarith

end TriangleGame.GroupModel.Chk
