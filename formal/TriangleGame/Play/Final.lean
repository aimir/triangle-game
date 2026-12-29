module

public import TriangleGame.Play.Lower

/-!
# From the two bounds to the threshold
-/

@[expose] public section

open Erdos778 Filter Topology

namespace TriangleGame

/-- Breaker wins with `q*(n)` pairs per turn if he wins with some number of pairs per turn. -/
theorem not_makerWins_qStar {n q : ℕ} (h : ¬ MakerWins n q) : ¬ MakerWins n (qStar n) :=
  Nat.sInf_mem (s := {q | ¬ MakerWins n q}) ⟨q, h⟩

/-- The lower bound for `q*(n)`. The hypothesis says that `q*(n)` is not the infimum of the empty set. -/
theorem le_qStar {n q : ℕ} (hn : 4 ≤ n) (h : ¬ MakerWins n q) : √(2 * n - 2) - 3 / 2 ≤ qStar n := by
  by_contra! hlt
  exact not_makerWins_qStar h (lowerBound n _ hn hlt)

/-- Theorem `T` of the text follows from the upper bound: `q*(n) / √n` tends to `√2`. -/
theorem threshold_of_upperBound (h : UpperBound) : ThresholdTheorem := by
  rw [ThresholdTheorem, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  -- From here on `√n` is larger than `4 / ε`, which absorbs the constants.
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 / ε) ^ 2)
  refine ⟨max (max N 4) M, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn4 : 4 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnM : (M : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hs : 4 / ε < √n := Real.lt_sqrt_of_sq_lt (hM.trans_le hnM)
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs4 : 4 < ε * √n := by rwa [div_lt_iff₀' hε] at hs
  -- Breaker wins with `⌈(√2 + ε/2) √n⌉` pairs per turn.
  have hup := hN n hnN ⌈(√2 + ε / 2) * √n⌉₊ (Nat.le_ceil _)
  have h1 : (qStar n : ℝ) < (√2 + ε / 2) * √n + 1 :=
    (Nat.cast_le.2 (Nat.sInf_le hup)).trans_lt (Nat.ceil_lt_add_one (by positivity))
  have h2 := le_qStar hn4 hup
  have h3 : √2 * √n ≤ √(2 * n - 2) + √2 := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n - 2 by linarith)
    have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h7 : 0 ≤ √(2 * n - 2 : ℝ) * √2 := by positivity
    nlinarith
  have h4 : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hs0]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hs0]
    linarith

end TriangleGame
