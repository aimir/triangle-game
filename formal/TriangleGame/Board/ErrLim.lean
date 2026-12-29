module

public import TriangleGame.Board.Cst
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The size of `q`, `j` and of the error terms for large `n`
-/

@[expose] public section

open Filter

namespace TriangleGame

/-! ### `q` -/

theorem sets_β_pos (K : Cst) : 0 < K.β := by linarith [K.β_gt]

theorem sets_C₀_pos (K : Cst) : 0 < K.C₀ := by
  have := sets_β_pos K
  have := K.η_pos
  unfold Cst.C₀
  positivity

theorem sets_le_q (K : Cst) (n : ℕ) : √(K.β * n) ≤ K.q n := Nat.le_ceil _

theorem sets_q_sq_ge (K : Cst) (n : ℕ) : K.β * n ≤ (K.q n : ℝ) ^ 2 := by
  have h : 0 ≤ K.β * n := mul_nonneg (sets_β_pos K).le n.cast_nonneg
  calc K.β * n = √(K.β * n) ^ 2 := (Real.sq_sqrt h).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sets_le_q K n) 2

theorem sets_q_pos (K : Cst) {n : ℕ} (hn : 0 < n) : 0 < K.q n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact Nat.ceil_pos.2 (Real.sqrt_pos.2 (mul_pos (sets_β_pos K) this))

theorem sets_q_le (K : Cst) {n : ℕ} (hn : 0 < n) : (K.q n : ℝ) ≤ 2 * √(K.β * n) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 ≤ √(K.β * n) := by
    rw [Real.one_le_sqrt]
    nlinarith [K.β_gt]
  have h3 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (K.β * n))).le
  unfold Cst.q
  linarith

theorem sets_q_sq_le (K : Cst) {n : ℕ} (hn : 0 < n) : (K.q n : ℝ) ^ 2 ≤ 4 * K.β * n := by
  have h : 0 ≤ K.β * n := mul_nonneg (sets_β_pos K).le n.cast_nonneg
  calc (K.q n : ℝ) ^ 2 ≤ (2 * √(K.β * n)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (sets_q_le K hn) 2
    _ = 4 * K.β * n := by rw [mul_pow, Real.sq_sqrt h]; ring

/-! ### Logarithms and `j` -/

theorem sets_log_tendsto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem sets_jn_tendsto : Tendsto (fun n : ℕ => (jn n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (tendsto_nat_ceil_atTop.comp (Real.tendsto_log_atTop.comp sets_log_tendsto))

/-- `24/j → 0`, in the form that is used. -/
theorem sets_div_jn_le (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, C / jn n ≤ δ := by
  have h := (tendsto_const_nhds (x := C)).div_atTop sets_jn_tendsto
  exact (h.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le

/-- A power of `ln n` is small against every power of `n`. -/
theorem sets_log_pow_le (k : ℕ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ k ≤ δ * (n : ℝ) ^ c := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hc).bound hδ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n h
  rw [Real.rpow_natCast] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)]

/-- `j² = o(ln n)`. -/
theorem sets_jn_sq_le {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, (jn n : ℝ) ^ 2 ≤ δ * Real.log n := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < δ / 4 by positivity)
  filter_upwards [sets_log_tendsto.eventually h1, sets_log_tendsto.eventually_ge_atTop 0,
    (Real.tendsto_log_atTop.comp sets_log_tendsto).eventually_ge_atTop 1] with n h h0 h2
  simp only [Function.comp_apply] at h2
  have h3 : (jn n : ℝ) ≤ 2 * Real.log (Real.log n) := by
    have := (Nat.ceil_lt_add_one (zero_le_one.trans h2)).le
    unfold jn
    linarith
  have h4 := (le_abs_self _).trans h
  rw [id, Real.norm_eq_abs, abs_of_nonneg h0] at h4
  calc (jn n : ℝ) ^ 2 ≤ (2 * Real.log (Real.log n)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
    _ = 4 * Real.log (Real.log n) ^ 2 := by ring
    _ ≤ δ * Real.log n := by linarith

theorem sets_jn_sq_le_log : ∀ᶠ n : ℕ in atTop, (jn n : ℝ) ^ 2 ≤ Real.log n := by
  simpa using sets_jn_sq_le one_pos

theorem sets_jn_le_log : ∀ᶠ n : ℕ in atTop, (jn n : ℝ) ≤ Real.log n := by
  filter_upwards [sets_jn_sq_le_log, sets_jn_tendsto.eventually_ge_atTop 1] with n h1 h2
  nlinarith

/-! ### The three parts of the error term -/

/-- `ln (2/w)` for the weights in `TestFam.Cal`. -/
theorem sets_log_weight {w : ℝ} (hw : 0 < w) : Real.log (2 / (w / 100)) = Real.log 200 + Real.log (1 / w) := by
  rw [← Real.log_mul (by norm_num) (by positivity)]
  congr 1
  field_simp
  norm_num

/-- `j² q ln³ n · C = o(n)`. -/
theorem sets_err_row (K : Cst) (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ l : ℝ,
    l ≤ A * Real.log n ^ 3 → (jn n : ℝ) ^ 2 * K.q n * (Real.log 200 + l) ≤ ε * n := by
  have hD : 0 < 2 * √K.β * (Real.log 200 + |A|) := by
    have := Real.sqrt_pos.2 (sets_β_pos K)
    have := Real.log_pos (show (1 : ℝ) < 200 by norm_num)
    positivity
  filter_upwards [sets_log_pow_le 4 (show (0 : ℝ) < 1 / 2 by norm_num) (div_pos hε hD), sets_jn_sq_le_log,
    sets_log_tendsto.eventually_ge_atTop 1, eventually_gt_atTop 0] with n h1 h2 h3 hn l hl
  have h200 := Real.log_pos (show (1 : ℝ) < 200 by norm_num)
  have hq := sets_q_le K hn
  rw [Real.sqrt_mul (sets_β_pos K).le] at hq
  have h4 : Real.log 200 + l ≤ (Real.log 200 + |A|) * Real.log n ^ 3 := by
    have h5 : 1 ≤ Real.log n ^ 3 := one_le_pow₀ h3
    have h6 : A * Real.log n ^ 3 ≤ |A| * Real.log n ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
    nlinarith
  rw [← Real.sqrt_eq_rpow] at h1
  have h7 : √(n : ℝ) * √n = n := Real.mul_self_sqrt n.cast_nonneg
  calc (jn n : ℝ) ^ 2 * K.q n * (Real.log 200 + l)
      ≤ (jn n : ℝ) ^ 2 * K.q n * ((Real.log 200 + |A|) * Real.log n ^ 3) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ Real.log n * (2 * (√K.β * √n)) * ((Real.log 200 + |A|) * Real.log n ^ 3) := by gcongr
    _ = 2 * √K.β * (Real.log 200 + |A|) * √n * Real.log n ^ 4 := by ring
    _ ≤ 2 * √K.β * (Real.log 200 + |A|) * √n * (ε / (2 * √K.β * (Real.log 200 + |A|)) * √n) := by gcongr
    _ = ε * (√n * √n) := by
      have h8 := (Real.sqrt_pos.2 (sets_β_pos K)).ne'
      have h9 : Real.log 200 + |A| ≠ 0 := by positivity
      field_simp
    _ = ε * n := by rw [h7]

/-- `j² q n ln n · C = o(n²)`. -/
theorem sets_err_bulk (K : Cst) (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ l : ℝ,
    l ≤ A * n * Real.log n → (jn n : ℝ) ^ 2 * K.q n * (Real.log 200 + l) ≤ ε * n ^ 2 := by
  filter_upwards [sets_err_row K |A| hε, sets_log_tendsto.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n h1 h3 hn l hl
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h200 := Real.log_pos (show (1 : ℝ) < 200 by norm_num)
  have h4 : Real.log 200 + l ≤ n * (Real.log 200 + |A| * Real.log n ^ 3) := by
    have h5 : Real.log n ≤ Real.log n ^ 3 := le_self_pow₀ h3 (by norm_num)
    have h6 : A * n * Real.log n ≤ n * (|A| * Real.log n ^ 3) := by
      calc A * n * Real.log n ≤ |A| * n * Real.log n := by gcongr; exact le_abs_self A
        _ ≤ |A| * n * Real.log n ^ 3 := by gcongr
        _ = _ := by ring
    nlinarith
  calc (jn n : ℝ) ^ 2 * K.q n * (Real.log 200 + l)
      ≤ (jn n : ℝ) ^ 2 * K.q n * (n * (Real.log 200 + |A| * Real.log n ^ 3)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = n * ((jn n : ℝ) ^ 2 * K.q n * (Real.log 200 + |A| * Real.log n ^ 3)) := by ring
    _ ≤ n * (ε * n) := mul_le_mul_of_nonneg_left (h1 _ le_rfl) n.cast_nonneg
    _ = ε * n ^ 2 := by ring

/-- The movement term of a row test is `o(n)`. -/
theorem sets_mov_row (K : Cst) (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ v : ℝ,
    v ≤ A * (n : ℝ) ^ (0.43 : ℝ) → 2 * jn n * K.q n * v ≤ ε * n := by
  have hD : 0 < 4 * √K.β * (|A| + 1) := by
    have := Real.sqrt_pos.2 (sets_β_pos K)
    positivity
  filter_upwards [sets_log_pow_le 1 (show (0 : ℝ) < 0.07 by norm_num) (div_pos hε hD), sets_jn_le_log,
    eventually_gt_atTop 0] with n h1 h2 hn v hv
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq := sets_q_le K hn
  rw [Real.sqrt_mul (sets_β_pos K).le, Real.sqrt_eq_rpow (n : ℝ)] at hq
  rw [pow_one] at h1
  have h4 : v ≤ (|A| + 1) * (n : ℝ) ^ (0.43 : ℝ) :=
    hv.trans (mul_le_mul_of_nonneg_right ((le_abs_self A).trans (by linarith)) (by positivity))
  have h5 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (0.43 : ℝ) * (n : ℝ) ^ (0.07 : ℝ) = n := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
    norm_num
  calc 2 * jn n * K.q n * v ≤ 2 * jn n * K.q n * ((|A| + 1) * (n : ℝ) ^ (0.43 : ℝ)) := by gcongr
    _ ≤ 2 * (ε / (4 * √K.β * (|A| + 1)) * (n : ℝ) ^ (0.07 : ℝ)) * (2 * (√K.β * (n : ℝ) ^ (1 / 2 : ℝ))) *
        ((|A| + 1) * (n : ℝ) ^ (0.43 : ℝ)) := by
      gcongr
      exact h2.trans h1
    _ = ε * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (0.43 : ℝ) * (n : ℝ) ^ (0.07 : ℝ)) := by
      have h6 := (Real.sqrt_pos.2 (sets_β_pos K)).ne'
      have h7 : |A| + 1 ≠ 0 := by positivity
      field_simp
      ring
    _ = ε * n := by rw [h5]

/-- The movement term of a bulk test is `o(n²)`. -/
theorem sets_mov_bulk (K : Cst) (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ v : ℝ,
    v ≤ A * n * K.q n / Real.log n ^ 2 → 2 * jn n * K.q n * v ≤ ε * n ^ 2 := by
  have hD : 0 < 8 * K.β * (|A| + 1) := by
    have := sets_β_pos K
    positivity
  filter_upwards [sets_log_tendsto.eventually_ge_atTop (8 * K.β * (|A| + 1) / ε), sets_jn_le_log,
    sets_log_tendsto.eventually_ge_atTop 1, eventually_gt_atTop 0] with n h1 h2 h3 hn v hv
  have hL : 0 < Real.log n := by linarith
  have h4 : v ≤ (|A| + 1) * n * K.q n / Real.log n ^ 2 := by
    refine hv.trans ?_
    gcongr
    exact (le_abs_self A).trans (by linarith)
  have hq := sets_q_sq_le K hn
  rw [div_le_iff₀ hε] at h1
  calc 2 * jn n * K.q n * v ≤ 2 * jn n * K.q n * ((|A| + 1) * n * K.q n / Real.log n ^ 2) := by gcongr
    _ ≤ 2 * Real.log n * K.q n * ((|A| + 1) * n * K.q n / Real.log n ^ 2) := by gcongr
    _ = 2 * (|A| + 1) * n * (K.q n : ℝ) ^ 2 / Real.log n := by
      field_simp
    _ ≤ 2 * (|A| + 1) * n * (4 * K.β * n) / Real.log n := by gcongr
    _ = 8 * K.β * (|A| + 1) * n ^ 2 / Real.log n := by ring
    _ ≤ (Real.log n * ε) * n ^ 2 / Real.log n := by gcongr
    _ = ε * n ^ 2 := by
      field_simp

end TriangleGame
