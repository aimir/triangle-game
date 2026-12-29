module

public import TriangleGame.Row.Tools
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Cutting the density of a partner (for Lemma `A:pay`)

Let `E` be the density `D` of a row and `M = ⟨E, φ⟩`. The text leaves out the first and the last tenth of the plays
into a set. Here we use the function `cut φ E = c · min (E, 4 / M)` with a factor `c ≤ 1`. It is given by a formula, so
it depends measurably on `E`, and it works for functions `φ` with values in `[0, 1]`, not only for sets.
It satisfies `⟨cut, φ⟩ = 2/3 ⟨E, φ⟩` and `⟨φ cut²⟩ ≤ 8/3`.
-/

@[expose] public section

open MeasureTheory Set

namespace TriangleGame.Row

/-- The loss `∫ (1 - 4 s (1 - s) / M)⁺ ds` is at most `M / 3`. -/
theorem loss_le {M : ℝ} (h0 : 0 < M) (h1 : M ≤ 1) :
    ∫ s in (0 : ℝ)..1, (1 - min 1 (4 / M * (s * (1 - s)))) ≤ M / 3 := by
  have hL : LB fun s : ℝ => 1 - min 1 (4 / M * (s * (1 - s))) := LB.of_cont (by fun_prop)
  have hP : LB fun s : ℝ => (1 - 2 / M * s) ^ 2 := LB.of_cont (by fun_prop)
  have key : ∀ s, 0 ≤ s → s ≤ 1 / 2 → 1 - min 1 (4 / M * (s * (1 - s))) ≤ (1 - 2 / M * s) ^ 2 ∧
      (M / 2 ≤ s → 1 - min 1 (4 / M * (s * (1 - s))) ≤ 0) := by
    intro s hs hs'
    have e : 4 / M * (s * (1 - s)) = 4 * (s * (1 - s)) / M := by ring
    constructor
    · rcases min_cases 1 (4 / M * (s * (1 - s))) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [sub_self]; positivity
      · have h2 : (1 - 2 / M * s) ^ 2 - (1 - 4 / M * (s * (1 - s))) = 4 * s ^ 2 * (1 - M) / M ^ 2 := by
          field_simp; ring
        have h3 : 0 ≤ 4 * s ^ 2 * (1 - M) / M ^ 2 := by
          have := sub_nonneg.2 h1
          positivity
        linarith
    · intro hM
      rw [min_eq_left, sub_self]
      rw [e, le_div_iff₀ h0]
      nlinarith
  have sym : ∀ a b : ℝ, ∫ s in (1 - b)..(1 - a), (1 - min 1 (4 / M * (s * (1 - s)))) =
      ∫ s in a..b, (1 - min 1 (4 / M * (s * (1 - s)))) := by
    intro a b
    rw [← intervalIntegral.integral_comp_sub_left _ 1]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [sub_sub_cancel, mul_comm s]
  have h2 : ∫ s in (0 : ℝ)..1 / 2, (1 - min 1 (4 / M * (s * (1 - s)))) ≤ M / 6 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hL.ii 0 (M / 2)) (hL.ii (M / 2) (1 / 2))]
    have h3 := hL.mono hP (a := 0) (b := M / 2) (by linarith) fun s hs =>
      (key s hs.1.le (by linarith [hs.2])).1
    have h4 := hL.mono (LB.const 0) (a := M / 2) (b := 1 / 2) (by linarith) fun s hs =>
      (key s (by linarith [hs.1]) hs.2.le).2 hs.1.le
    have h5 : ∫ s in (0 : ℝ)..M / 2, (1 - 2 / M * s) ^ 2 = M / 6 := by
      have hd : ∀ s ∈ uIcc 0 (M / 2), HasDerivAt (fun s => -(M / 6) * (1 - 2 / M * s) ^ 3)
          ((1 - 2 / M * s) ^ 2) s := by
        intro s _
        have h1 : HasDerivAt (fun s => 1 - 2 / M * s) (-(2 / M * 1)) s :=
          ((hasDerivAt_id' s).const_mul (2 / M)).const_sub 1
        have h2 := (h1.fun_pow 3).const_mul (-(M / 6))
        have e : -(M / 6) * (((3 : ℕ) : ℝ) * (1 - 2 / M * s) ^ (3 - 1) * -(2 / M * 1)) =
            (1 - 2 / M * s) ^ 2 * (M / M) := by push_cast; ring
        rwa [e, div_self h0.ne', mul_one] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hP.ii _ _)]
      field_simp
      norm_num
    simp only [intervalIntegral.integral_zero] at h4
    linarith
  have h3 := sym 0 (1 / 2)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hL.ii 0 (1 / 2)) (hL.ii (1 / 2) 1)]
  norm_num at h3 h2 ⊢
  linarith

/-- `e^{-2θ} ≤ 1 - (9/28) θ` on `[0, 8/3]`. -/
theorem exp_le_of_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 8 / 3) : Real.exp (-2 * θ) ≤ 1 - 9 / 28 * θ := by
  have h2 : Real.exp (-(16 / 3)) ≤ 1 / 7 := by
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h3 : Real.exp 3 ≤ Real.exp (16 / 3) := Real.exp_le_exp.2 (by norm_num)
    have h4 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr; exact Real.exp_one_gt_two.le
    linarith
  have h3 := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-(16 / 3)))
    (sub_nonneg.2 (by linarith : 3 / 8 * θ ≤ 1)) (by linarith : 0 ≤ 3 / 8 * θ) (by ring)
  have h4 : (1 - 3 / 8 * θ) • (0 : ℝ) + (3 / 8 * θ) • (-(16 / 3) : ℝ) = -2 * θ := by
    simp only [smul_eq_mul]; ring
  rw [h4] at h3
  simp only [smul_eq_mul, Real.exp_zero] at h3
  have := mul_le_mul_of_nonneg_left h2 h0
  linarith

variable {Ω : Type*} [Fintype Ω]

/-- The density `E` cut off at the height `4 / ⟨E, φ⟩`, with a factor that makes `⟨cut, φ⟩ = 2/3 ⟨E, φ⟩`. -/
noncomputable def cut (m φ E : Ω → ℝ) (ω : Ω) : ℝ :=
  min 1 (2 * ip m E φ / (3 * ip m (fun ω => min (E ω) (4 / ip m E φ)) φ)) * min (E ω) (4 / ip m E φ)

variable {m φ : Ω → ℝ}

theorem cut_nonneg (hm : ∀ ω, 0 < m ω) (h0 : ∀ ω, 0 ≤ φ ω) {E : Ω → ℝ} (hE : ∀ ω, 0 ≤ E ω) (ω : Ω) :
    0 ≤ cut m φ E ω := by
  have h1 := ip_nonneg hm hE h0
  have h2 : ∀ ω, 0 ≤ min (E ω) (4 / ip m E φ) := fun ω => le_min (hE ω) (by positivity)
  have h3 := ip_nonneg hm h2 h0
  exact mul_nonneg (le_min zero_le_one (by positivity)) (h2 ω)

theorem cut_le (hm : ∀ ω, 0 < m ω) (h0 : ∀ ω, 0 ≤ φ ω) {E : Ω → ℝ} (hE : ∀ ω, 0 ≤ E ω) (ω : Ω) :
    cut m φ E ω ≤ E ω := by
  have h1 := ip_nonneg hm hE h0
  have h2 : 0 ≤ min (E ω) (4 / ip m E φ) := le_min (hE ω) (by positivity)
  exact (mul_le_of_le_one_left h2 (min_le_left _ _)).trans (min_le_left _ _)

theorem lb_cut (hm : ∀ ω, 0 < m ω) (h0 : ∀ ω, 0 ≤ φ ω) {E : ℝ → Ω → ℝ} (hE : ∀ ω, LB fun t => E t ω)
    (hE0 : ∀ t ω, 0 ≤ E t ω) (ω : Ω) : LB fun t => cut m φ (E t) ω := by
  have h1 : Measurable fun t => ip m (E t) φ := (lb_ip hE fun ω => LB.const (φ ω)).meas
  have h2 : ∀ ω, Measurable fun t => min (E t ω) (4 / ip m (E t) φ) := fun ω =>
    (hE ω).meas.min (measurable_const.div h1)
  have h3 : Measurable fun t => ip m (fun ω => min (E t ω) (4 / ip m (E t) φ)) φ :=
    Finset.measurable_fun_sum _ fun ω _ => ((h2 ω).mul_const _).const_mul _
  refine ⟨(measurable_const.min ((h1.const_mul 2).div (h3.const_mul 3))).mul (h2 ω), fun R => ?_⟩
  obtain ⟨B, hB⟩ := (hE ω).bdd R
  refine ⟨B, fun t ht => ?_⟩
  rw [abs_of_nonneg (cut_nonneg hm h0 (hE0 t) ω)]
  exact (cut_le hm h0 (hE0 t) ω).trans ((le_abs_self _).trans (hB t ht))

variable [DecidableEq Ω] {r : Row Ω}

/-- At least two thirds of `⟨D, φ⟩` are left below the height `4 / ⟨D, φ⟩`. -/
theorem two_thirds_le (hm : ∀ ω, 0 < m ω) (h0 : ∀ ω, 0 ≤ φ ω) (hφ : ∀ ω, φ ω ≤ 1) (hr : r.Valid hfun m)
    {M : ℝ} (hM : ip m (r.D m r.x) φ = M) (hM0 : 0 < M) :
    2 / 3 * M ≤ ip m (fun ω => min (r.D m r.x ω) (4 / M)) φ := by
  have hM' : M = ∫ s in (0 : ℝ)..r.x, φ (r.k s) := hM ▸ hr.ip_D hm φ r.x
  have hx := hr.x_nonneg
  have hk := hr.lb_comp_k φ
  have hM1 : M ≤ 1 := by
    have := hk.mono (LB.const 1) hx fun s _ => hφ (r.k s)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at this
    linarith [hr.x_le_one]
  let w : ℝ → ℝ := fun s => min 1 (4 / M * (s * (1 - s)))
  have hw : LB w := LB.of_cont (by fun_prop)
  have hw1 : ∀ s, w s ≤ 1 := fun s => min_le_left _ _
  -- the plays with the weight `w` lie below both bounds
  have h1 : ∀ ω, (∫ s in (0 : ℝ)..r.x, if r.k s = ω then w s else 0) / m ω ≤ min (r.D m r.x ω) (4 / M) := by
    intro ω
    refine le_min ?_ ?_
    · refine div_le_div_of_nonneg_right ((hr.lb_ite_mul hw ω).mono (hr.lb_ite ω) hx fun s _ => ?_) (hm ω).le
      split_ifs
      exacts [hw1 s, le_rfl]
    · have h2 : (∫ s in (0 : ℝ)..r.x, if r.k s = ω then w s else 0) ≤
          ∫ s in (0 : ℝ)..r.x, 4 / M * if r.k s = ω then 2 * r.rho hfun m s else 0 := by
        refine (hr.lb_ite_mul hw ω).mono
          ((hr.lb_ite_mul ((hr.lb_rho lb_hfun).const_mul 2) ω).const_mul _) hx fun s _ => ?_
        split_ifs
        · refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have h1 : hfun s ≤ r.rho hfun m s := le_max_right _ _
          have h2 : hfun s = s * (1 - s) / 2 := rfl
          linarith
        · simp
      rw [intervalIntegral.integral_const_mul] at h2
      have h3 := div_le_div_of_nonneg_right h2 (hm ω).le
      have h4 := mul_le_mul_of_nonneg_left (hr.free_le_one ω) (by positivity : (0 : ℝ) ≤ 4 / M)
      rw [mul_div_assoc] at h3
      simp only [Row.free] at h4
      linarith
  have h2 : ∫ s in (0 : ℝ)..r.x, w s * φ (r.k s) ≤ ip m (fun ω => min (r.D m r.x ω) (4 / M)) φ := by
    rw [← hr.ip_density hm hw φ]
    exact ip_mono hm fun ω => mul_le_mul_of_nonneg_right (h1 ω) (h0 ω)
  have hL : LB fun s => 1 - w s := (LB.const 1).sub hw
  have h3 : ∫ s in (0 : ℝ)..r.x, (φ (r.k s) - w s * φ (r.k s)) ≤ ∫ s in (0 : ℝ)..r.x, (1 - w s) :=
    (hk.sub (hw.mul hk)).mono hL hx fun s _ => by
      have := mul_le_mul_of_nonneg_left (hφ (r.k s)) (sub_nonneg.2 (hw1 s))
      linarith
  have h4 : ∫ s in (0 : ℝ)..r.x, (1 - w s) ≤ ∫ s in (0 : ℝ)..1, (1 - w s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hL.ii 0 r.x) (hL.ii r.x 1)]
    have := intervalIntegral.integral_nonneg (μ := volume) hr.x_le_one
      fun s _ => sub_nonneg.2 (hw1 s)
    linarith
  rw [intervalIntegral.integral_sub (hk.ii _ _) ((hw.mul hk).ii _ _), ← hM'] at h3
  have h5 := loss_le hM0 hM1
  linarith

theorem ip_cut (hm : ∀ ω, 0 < m ω) (h0 : ∀ ω, 0 ≤ φ ω) (hφ : ∀ ω, φ ω ≤ 1) (hr : r.Valid hfun m) :
    ip m (cut m φ (r.D m r.x)) φ = 2 / 3 * ip m (r.D m r.x) φ ∧
      mean m (fun ω => φ ω * cut m φ (r.D m r.x) ω ^ 2) ≤ 8 / 3 := by
  have hD := Valid.D_nonneg (r := r) hm hr.x_nonneg
  obtain ⟨M, hM⟩ : ∃ M, ip m (r.D m r.x) φ = M := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ ip_nonneg hm hD h0
  unfold cut
  rw [hM]
  rcases hM0.eq_or_lt with rfl | hpos
  · simp only [mul_zero, zero_div, div_zero, zero_le_one, min_eq_right, zero_mul]
    norm_num [ip, mean]
  have hq := two_thirds_le hm h0 hφ hr hM hpos
  obtain ⟨q, hq'⟩ : ∃ q, ip m (fun ω => min (r.D m r.x ω) (4 / M)) φ = q := ⟨_, rfl⟩
  rw [hq'] at hq ⊢
  have hq0 : 0 < q := by linarith
  have hc : 2 * M / (3 * q) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [min_eq_right hc]
  obtain ⟨c, hc'⟩ : ∃ c, 2 * M / (3 * q) = c := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [← hc']; positivity
  have hcq : c * q = 2 / 3 * M := by rw [← hc']; field_simp
  rw [hc'] at hc ⊢
  constructor
  · rw [← hcq, ← hq', ip, ip, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  · have h1 : mean m (fun ω => φ ω * (c * min (r.D m r.x ω) (4 / M)) ^ 2) ≤ c ^ 2 * (4 / M) * q := by
      rw [← hq', mean, ip, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      have h2 : 0 ≤ min (r.D m r.x ω) (4 / M) := le_min (hD ω) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (min_le_right (r.D m r.x ω) (4 / M))
        (mul_nonneg (mul_nonneg (sq_nonneg c) (mul_nonneg (hm ω).le (h0 ω))) h2)
      linarith
    have h2 : c ^ 2 * (4 / M) * q = c * (8 / 3) := by
      rw [show c ^ 2 * (4 / M) * q = c * (4 / M) * (c * q) by ring, hcq]; field_simp; ring
    linarith

/-- The hits of two partners: `1 - e^{-2⟨E, E'⟩}` is at least `(9/28) ⟨φ cut E, cut E'⟩`. -/
theorem one_sub_exp_ge (hm : ∀ ω, 0 < m ω) (h0 : ∀ ω, 0 ≤ φ ω) (hφ : ∀ ω, φ ω ≤ 1) {r' : Row Ω}
    (hr : r.Valid hfun m) (hr' : r'.Valid hfun m) :
    9 / 28 * mean m (fun ω => φ ω * (cut m φ (r.D m r.x) ω * cut m φ (r'.D m r'.x) ω)) ≤
      1 - Real.exp (-2 * ip m (r.D m r.x) (r'.D m r'.x)) := by
  have hD := Valid.D_nonneg (r := r) hm hr.x_nonneg
  have hD' := Valid.D_nonneg (r := r') hm hr'.x_nonneg
  have c0 := cut_nonneg hm h0 hD
  have c0' := cut_nonneg hm h0 hD'
  have h1 := (ip_cut hm h0 hφ hr).2
  have h2 := (ip_cut hm h0 hφ hr').2
  obtain ⟨θ, hθ⟩ : ∃ θ, mean m (fun ω => φ ω * (cut m φ (r.D m r.x) ω * cut m φ (r'.D m r'.x) ω)) = θ :=
    ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ mean_nonneg hm fun ω => mul_nonneg (h0 ω) (mul_nonneg (c0 ω) (c0' ω))
  have hθ1 : 2 * θ ≤ 8 / 3 + 8 / 3 := by
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← hθ, mean, mean, mean, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have := mul_nonneg (mul_nonneg (hm ω).le (h0 ω))
      (sq_nonneg (cut m φ (r.D m r.x) ω - cut m φ (r'.D m r'.x) ω))
    linarith
  have h3 : θ ≤ ip m (r.D m r.x) (r'.D m r'.x) := by
    rw [← hθ]
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hm ω).le
    exact (mul_le_of_le_one_left (mul_nonneg (c0 ω) (c0' ω)) (hφ ω)).trans
      (mul_le_mul (cut_le hm h0 hD ω) (cut_le hm h0 hD' ω) (c0' ω) (hD ω))
  have h4 := exp_le_of_le hθ0 (by linarith)
  have h5 : Real.exp (-2 * ip m (r.D m r.x) (r'.D m r'.x)) ≤ Real.exp (-2 * θ) :=
    Real.exp_le_exp.2 (by linarith)
  rw [hθ]
  linarith

end TriangleGame.Row
