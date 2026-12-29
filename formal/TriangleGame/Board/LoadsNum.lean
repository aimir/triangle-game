module

public import TriangleGame.Board.Cst
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Loads: the numbers

The inequalities between `ln n`, `ℓ` and `q` that are used in the proof of Lemma 11 (`B:load`) of the text.
-/

@[expose] public section

open Filter

namespace TriangleGame

/-- `n` is large enough for the proof of Lemma 11. -/
structure LoadsBig (K : Cst) (n : ℕ) : Prop where
  n_pos : 1 ≤ n
  log_ge : 24 ≤ Real.log n
  log_ρ : 1920 / K.ρ ≤ Real.log n ^ 2
  log_η : 12 / K.η + Real.log n ^ 2 + 1 ≤ Real.log n ^ 5 / 2
  ell_ge : Real.log n ^ 6 ≤ elln n
  q_ge : elln n * Real.log n ^ 6 ≤ K.q n

theorem loads_big (K : Cst) : ∃ N₀, ∀ n ≥ N₀, LoadsBig K n := by
  rw [← eventually_atTop]
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in atTop, Real.log n ^ 6 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    have := (isLittleO_log_rpow_rpow_atTop 6 (by norm_num : (0 : ℝ) < 1 / 10)).bound one_pos
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this, eventually_ge_atTop 1] with n hn hn1
    have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
    exact_mod_cast hn
  have h2 : ∀ᶠ n : ℕ in atTop, Real.log n ^ 6 ≤ 1 / 2 * (n : ℝ) ^ (2 / 5 : ℝ) := by
    have := (isLittleO_log_rpow_rpow_atTop 6 (by norm_num : (0 : ℝ) < 2 / 5)).bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this, eventually_ge_atTop 1] with n hn hn1
    have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
    exact_mod_cast hn
  filter_upwards [h1, h2, eventually_ge_atTop 1, hlog.eventually_ge_atTop 24,
    hlog.eventually_ge_atTop (1920 / K.ρ), hlog.eventually_ge_atTop (12 / K.η)] with n h1 h2 h3 h4 h5 h6
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hL
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL3 : L ^ 2 * 24 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
  have hL5 : L ^ 3 * 576 ≤ L ^ 5 := by
    have : 576 ≤ L ^ 2 := by nlinarith
    nlinarith [pow_pos (by linarith : 0 < L) 3]
  refine ⟨h3, h4, h5.trans hL2, ?_, h1.trans (Nat.le_ceil _), ?_⟩
  · nlinarith
  · have hle : (elln n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 10 : ℝ) := by
      have h7 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ))).le
      unfold elln
      linarith
    calc (elln n : ℝ) * L ^ 6 ≤ 2 * (n : ℝ) ^ (1 / 10 : ℝ) * (1 / 2 * (n : ℝ) ^ (2 / 5 : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ) := by ring
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num
      _ = √n := (Real.sqrt_eq_rpow _).symm
      _ ≤ √(K.β * n) := Real.sqrt_le_sqrt (by nlinarith [K.β_gt])
      _ ≤ K.q n := Nat.le_ceil _

end TriangleGame
