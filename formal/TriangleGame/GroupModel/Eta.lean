module

public import TriangleGame.GroupModel.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The function `η` and the density bound `ν`

`Nfun r x = ∫_0^x (1 - η (min s (1-s)) / r)⁺ ds`. Its value at `x = 1` is the constant `ν` of the paper.
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology MeasureTheory

/-- `η` as a sum of ramps. -/
theorem eta_eq (e : ℝ) : eta e = 0.36 * e + 0.1375 * max (e - 0.01) 0 + 0.0325 * max (e - 0.05) 0
    - 0.13 * max (e - 0.1) 0 - 0.1 * max (e - 0.15) 0 - 0.3 * max (e - 0.2) 0 := by
  unfold eta
  rcases le_or_gt e 0.01 with h1 | h1
  · rw [ite_eq_left h1, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rw [ite_eq_right (by linarith), max_eq_left (by linarith : (0:ℝ) ≤ e - 0.01)]
  rcases le_or_gt e 0.05 with h2 | h2
  · rw [ite_eq_left h2, max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rw [ite_eq_right (by linarith), max_eq_left (by linarith : (0:ℝ) ≤ e - 0.05)]
  rcases le_or_gt e 0.1 with h3 | h3
  · rw [ite_eq_left h3, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  rw [ite_eq_right (by linarith), max_eq_left (by linarith : (0:ℝ) ≤ e - 0.1)]
  rcases le_or_gt e 0.15 with h4 | h4
  · rw [ite_eq_left h4, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rw [ite_eq_right (by linarith), max_eq_left (by linarith : (0:ℝ) ≤ e - 0.15)]
  rcases le_or_gt e 0.2 with h5 | h5
  · rw [ite_eq_left h5, max_eq_right (by linarith)]
    ring
  rw [ite_eq_right (by linarith), max_eq_left (by linarith : (0:ℝ) ≤ e - 0.2)]
  ring

@[fun_prop]
theorem eta_continuous : Continuous eta := by
  rw [show eta = _ from funext eta_eq]
  fun_prop

theorem eta_mono : Monotone eta := by
  intro x y h
  unfold eta
  split_ifs <;> linarith

theorem eta_nonneg {e : ℝ} (h : 0 ≤ e) : 0 ≤ eta e := by
  unfold eta
  split_ifs <;> linarith

theorem eta_pos {e : ℝ} (h : 0 < e) : 0 < eta e := by
  unfold eta
  split_ifs <;> linarith

theorem eta_le (e : ℝ) : eta e ≤ 0.085 := by
  unfold eta
  split_ifs <;> linarith

theorem eta_of_le {e : ℝ} (h : e ≤ 0.01) : eta e = 0.36 * e := by
  unfold eta
  rw [ite_eq_left h]

/-- `η e ≥ .36 e` as long as `e ≤ .2`. -/
theorem le_eta {e : ℝ} (_h0 : 0 ≤ e) (h : e ≤ 0.2) : 0.36 * e ≤ eta e := by
  unfold eta
  split_ifs <;> linarith

/-- The bound for `ρ` in row `a` at the level `x`. -/
noncomputable def rlow (x : ℝ) : ℝ := eta (min x (1 - x))

@[fun_prop]
theorem rlow_continuous : Continuous rlow := by
  unfold rlow
  fun_prop

theorem rlow_le_eta_edge (x y : ℝ) : rlow x ≤ eta (edge x y) := by
  apply eta_mono
  unfold edge
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (le_max_left _ _)
  · rw [max_eq_left h]; exact (min_le_right _ _).trans (le_max_right _ _)

theorem rlow_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ rlow x :=
  eta_nonneg (le_min h0 (by linarith))

/-- `∫_0^x (1 - η (min s (1-s)) / r)⁺ ds`. -/
noncomputable def Nfun (r x : ℝ) : ℝ := ∫ s in (0:ℝ)..x, max (1 - rlow s / r) 0

theorem Nfun_integrand_cont (r : ℝ) : Continuous fun s ↦ max (1 - rlow s / r) 0 := by
  fun_prop

theorem Nfun_zero (r : ℝ) : Nfun r 0 = 0 := by simp [Nfun]

theorem Nfun_deriv (r x : ℝ) : HasDerivAt (Nfun r) (max (1 - rlow x / r) 0) x :=
  (Nfun_integrand_cont r).integral_hasStrictDerivAt 0 x |>.hasDerivAt

theorem Nfun_mono (r : ℝ) : Monotone (Nfun r) :=
  monotone_of_deriv_nonneg (fun x ↦ (Nfun_deriv r x).differentiableAt) fun x ↦ by
    rw [(Nfun_deriv r x).deriv]; exact le_max_right _ _

theorem Nfun_continuous (r : ℝ) : Continuous (Nfun r) :=
  continuous_iff_continuousAt.2 fun x ↦ (Nfun_deriv r x).continuousAt

end TriangleGame.GroupModel
