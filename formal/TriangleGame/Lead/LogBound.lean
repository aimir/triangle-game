module

public import TriangleGame.Lead.Ladder
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `q*(n) ≥ √(2n) + ln(n)/250 - C`

The numbers for the ladder, and the theorem. See `LOG_BLUEPRINT.md`.
-/

@[expose] public section

open Finset Erdos778

namespace TriangleGame

namespace Lead

theorem two_mul_sq_le_two_pow {K : ℕ} (hK : 20 ≤ K) : 2 * (K + 2) ^ 2 ≤ 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [pow_succ 2 K]
    nlinarith

/-- Maker wins if `n ≥ q²/2 + 5q - 0.74 K q`, where `K` is about `log₂ q / 120`. -/
theorem force_ladder {n q K : ℕ} (hK : 20 ≤ K) (hq : 2 ^ (120 * K) ≤ q)
    (hn : (q : ℝ) ^ 2 / 2 + 5 * q ≤ n + 37 / 50 * K * q) : Force q (fun _ => False) (Pos.start n) := by
  -- Everything is a power of `a = 2 ^ K`.
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ K := ⟨_, rfl⟩
  have hpow : ∀ i, 2 ^ (i * K) = a ^ i := fun i => by rw [ha, ← pow_mul, mul_comm]
  have ha20 : 2 ^ 20 ≤ a := ha ▸ Nat.pow_le_pow_right two_pos hK
  have hKa : K < a := ha ▸ Nat.lt_two_pow_self
  have ha0 : 0 < a := by omega
  rw [hpow] at hq
  have hle : ∀ i ≤ 120, a ^ i ≤ q := fun i hi => (Nat.pow_le_pow_right ha0 hi).trans hq
  have hq2 : 2 ^ 20 * a ≤ q := (Nat.mul_le_mul_right a ha20).trans (by simpa [sq] using hle 2 (by norm_num))
  have hm : 4096 * (q / 4096) ≤ q := Nat.mul_div_le _ _
  have hm' : q ≤ 5000 * (q / 4096) := by omega
  have h19 : 2 ^ 20 * a ^ 19 ≤ a ^ 20 := by
    rw [pow_succ' a 19]
    exact Nat.mul_le_mul_right _ ha20
  have ha19 : a ≤ a ^ 19 := Nat.le_self_pow (by norm_num) a
  refine force_of_params (m := q / 4096) (D := a ^ 20)
    ⟨hm, hm', by omega, two_mul_sq_le_two_pow hK, ?_, by omega, ?_, ?_, hn⟩ ?_
  · rw [hpow]
    calc 2 * (K * (q / 4096) + q * a ^ 19) ≤ 2 * (a ^ 19 * (q / 4096) + 5000 * (q / 4096) * a ^ 19) := by
          gcongr
          omega
      _ = q / 4096 * (10002 * a ^ 19) := by ring
      _ ≤ q / 4096 * a ^ 20 := Nat.mul_le_mul_left _ (by omega)
  · rw [← pow_mul]
    exact hle _ (by norm_num)
  · rw [hpow]
    calc (160000 * (a ^ 20) ^ 2 * a ^ 19) ^ 2 = 160000 ^ 2 * a ^ 118 := by ring
      _ ≤ a ^ 2 * a ^ 118 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
      _ = a ^ 120 := by ring
      _ ≤ q := hq
  · -- There are enough vertices.
    rw [hpow]
    have h1 : 2 * (K + a ^ 19) ≤ q := by have := hle 20 (by norm_num); omega
    have h2 : 2 * ((K : ℝ) + a ^ 19) ≤ q := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ K * q := by positivity
    have h5 : (q : ℝ) * a ^ 19 ≤ n := by nlinarith
    exact_mod_cast h5

/-- The number `K` of steps for a given `q`. -/
theorem exists_steps : ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ K : ℕ, 20 ≤ K ∧ 2 ^ (120 * K) ≤ q ∧
    Real.log q ≤ 120 * (K + 1) * Real.log 2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = 120 * 20 := ⟨_, rfl⟩
  refine ⟨2 ^ M, fun q hq => ?_⟩
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos two_pos) hq).ne'
  have h1 : M ≤ Nat.log 2 q := Nat.le_log_of_pow_le one_lt_two hq
  refine ⟨Nat.log 2 q / 120, by omega, ?_, ?_⟩
  · exact (Nat.pow_le_pow_right two_pos (Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self 2 hq0)
  · have h2 : q ≤ 2 ^ (120 * (Nat.log 2 q / 120 + 1)) :=
      (Nat.lt_pow_succ_log_self one_lt_two q).le.trans (Nat.pow_le_pow_right two_pos (by omega))
    have h3 : Real.log q ≤ Real.log ((2 : ℝ) ^ (120 * (Nat.log 2 q / 120 + 1))) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2)
    rw [Real.log_pow] at h3
    push_cast at h3 ⊢
    exact h3

end Lead

open Lead

/-- Maker wins with every bias up to `√(2n) + ln(n)/250 - 6`, if `n` is large. -/
theorem maker_log : ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, (q : ℝ) ≤ √(2 * n) + (Real.log n / 250 - 6) → MakerWins n q := by
  obtain ⟨q₀, hsteps⟩ := exists_steps
  -- `n` is so large that `h ≥ 1` and `√n ≥ q₀`.
  refine ⟨max 4 (max (q₀ ^ 2) ⌈Real.exp 1750⌉₊), fun n hn q hq => ?_⟩
  rw [ge_iff_le, max_le_iff, max_le_iff, Nat.ceil_le] at hn
  obtain ⟨hn4, hn1, hn2⟩ := hn
  have hn0 : (0 : ℝ) < n := (Real.exp_pos _).trans_le hn2
  have hlog : 1750 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 hn2
  set h := Real.log n / 250 - 6 with hh
  have hh1 : 1 ≤ h := by linarith
  -- The largest bias.
  set Q := ⌊√(2 * n) + h⌋₊ with hQ
  have hQ1 : (Q : ℝ) ≤ √(2 * n) + h := Nat.floor_le (by positivity)
  have hQ2 : √(2 * n) + h < Q + 1 := Nat.lt_floor_add_one _
  have hsq : √(2 * n) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ √(2 * n : ℝ) := by
    have h1 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hQn : (n : ℝ) ≤ Q ^ 2 := by nlinarith
  have hQ0 : q₀ ≤ Q := (Nat.pow_le_pow_iff_left two_ne_zero).1 (hn1.trans (by exact_mod_cast hQn))
  obtain ⟨K, hK, hKQ, hKlog⟩ := hsteps Q hQ0
  -- `0.74 K - 5 ≥ h`.
  have hKh : h ≤ 37 / 50 * K - 5 := by
    have h1 : Real.log n ≤ 2 * Real.log Q := by
      have := Real.log_le_log hn0 hQn
      rwa [Real.log_pow] at this
    have h2 := Real.log_two_lt_d9
    have h3 : 120 * ((K : ℝ) + 1) * Real.log 2 ≤ 120 * (K + 1) * 0.6931471808 := by gcongr
    linarith
  have hwin : Force Q (fun _ => False) (Pos.start n) := by
    refine force_ladder hK hKQ ?_
    have h1 : ((Q : ℝ) - h) ^ 2 ≤ 2 * n := by
      rw [← hsq]
      have h2 : h ≤ Q := by linarith
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : h * Q ≤ (37 / 50 * K - 5) * Q := mul_le_mul_of_nonneg_right hKh (Nat.cast_nonneg _)
    nlinarith [sq_nonneg h]
  -- A smaller bias is better for Maker.
  obtain rfl | hq0 := Nat.eq_zero_or_pos q
  · exact makerWins_zero hn4
  · exact makerWins_of_force hq0 (hwin.anti (Nat.le_floor hq))

/-- A logarithmic lower bound: `q*(n) ≥ √(2n) + ln(n)/250 - C`. -/
theorem qStar_ge_sqrt_add_log : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → √(2 * n) + Real.log n / 250 - C ≤ qStar n := by
  obtain ⟨N, hN⟩ := maker_log
  refine ⟨√(2 * N) + Real.log N / 250 + 6, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain h | h := le_total N n
  · have h1 : ¬ MakerWins n (qStar n) := Nat.sInf_mem (s := {q | ¬ MakerWins n q}) ⟨_, not_makerWins_card n⟩
    have h2 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have h3 : 0 ≤ √(2 * N : ℝ) := Real.sqrt_nonneg _
    by_contra! h4
    exact h1 (hN n h _ (by linarith))
  · -- For the finitely many small `n` the left side is negative.
    have h1 : √(2 * n : ℝ) ≤ √(2 * N) := Real.sqrt_le_sqrt (by gcongr)
    have h2 : Real.log n ≤ Real.log N := Real.log_le_log hn0 (by exact_mod_cast h)
    have h3 : (0 : ℝ) ≤ qStar n := Nat.cast_nonneg _
    linarith

end TriangleGame
