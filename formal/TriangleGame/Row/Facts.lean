module

public import TriangleGame.Row.Cut
public import TriangleGame.Row.Corner
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Four facts about a row (Section 3 of the text)
-/

@[expose] public section

open MeasureTheory Set

namespace TriangleGame.Row

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- `Δ = 2 ∫ (t - A_t) dt`: how much Maker wastes in the row. -/
noncomputable def waste (m : Ω → ℝ) (r : Row Ω) : ℝ := 2 * ∫ t in (0 : ℝ)..r.x, (t - r.A m t)

/-- `u(ω)`: how often `ω` was hit. -/
noncomputable def u (r : Row Ω) (ω : Ω) : ℝ := ∫ t in (0 : ℝ)..r.x, 2 * r.E t ω

variable {m : Ω → ℝ} {r : Row Ω}

/-- (R1) as a rule for means: `⟨D^t, φ⟩ = ∫ φ(k(s)) ds`. -/
theorem ip_D (hm : ∀ ω, 0 < m ω) (hr : r.Valid hfun m) {t : ℝ} (φ : Ω → ℝ) :
    ip m (r.D m t) φ = ∫ s in (0 : ℝ)..t, φ (r.k s) := hr.ip_D hm φ t

theorem mean_D (hm : ∀ ω, 0 < m ω) (hr : r.Valid hfun m) (t : ℝ) : mean m (r.D m t) = t := by
  have := hr.ip_D hm (fun _ => 1) t
  simpa [ip, mean] using this

/-- `t - A_t` as an integral over the earlier plays. -/
theorem sub_A (hm : ∀ ω, 0 < m ω) (hr : r.Valid hfun m) (t : ℝ) :
    t - r.A m t = ∫ s in (0 : ℝ)..t, (1 - r.G t (r.k s)) := by
  rw [intervalIntegral.integral_sub ((LB.const 1).ii _ _) ((hr.lb_comp_k _).ii _ _), A, hr.ip_D hm]
  simp

theorem A_le (hm : ∀ ω, 0 < m ω) (hr : r.Valid hfun m) {t : ℝ} (ht : 0 ≤ t) : r.A m t ≤ t := by
  have := intervalIntegral.integral_nonneg (μ := volume) ht
    fun s _ => sub_nonneg.2 (hr.G_le_one t (r.k s))
  rw [← sub_A hm hr] at this
  linarith

theorem waste_nonneg (hm : ∀ ω, 0 < m ω) (hr : r.Valid hfun m) : 0 ≤ r.waste m :=
  mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hr.x_nonneg
    fun _ ht => sub_nonneg.2 (A_le hm hr ht.1))

/-- `Δ = x² - 2 ∫ A_t dt`. -/
theorem waste_eq (hr : r.Valid hfun m) : r.waste m = r.x ^ 2 - 2 * ∫ t in (0 : ℝ)..r.x, r.A m t := by
  rw [waste, intervalIntegral.integral_sub (LB.id.ii _ _) (hr.lb_A.ii _ _), integral_id]
  ring

/-- Fact 1 with the free claims and the hits in place of `H`. -/
theorem one_sub_le (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) (hr : r.Valid hfun m) :
    mean m (fun ω => 1 - r.free hfun m r.x ω - r.hits r.x ω) ≤ (1 - r.x) ^ 2 - r.waste m := by
  have e : mean m (fun ω => 1 - r.free hfun m r.x ω - r.hits r.x ω) =
      1 - mean m (r.free hfun m r.x) - mean m (r.hits r.x) := by
    simp only [mean, mul_sub, Finset.sum_sub_distrib, mul_one, h1]
  have hρ := (hr.lb_rho lb_hfun).const_mul 2
  have e1 : mean m (r.free hfun m r.x) = ∫ t in (0 : ℝ)..r.x, 2 * r.rho hfun m t := by
    have := hr.ip_density hm hρ (fun _ => 1) r.x
    simp only [ip, mul_one] at this
    exact this
  have e2 : mean m (r.hits r.x) = ∫ t in (0 : ℝ)..r.x, 2 * r.C m t := by
    unfold mean hits
    rw [sum_integral fun ω => ((hr.lb_E ω).const_mul 2).mul (hr.lb_H ω)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [C, ip, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 := ((LB.const 2).sub (hr.lb_A.const_mul 2)).mono (hρ.add (hr.lb_C.const_mul 2)) hr.x_nonneg
    fun t _ => by
      have : 1 - r.A m t - r.C m t ≤ r.rho hfun m t := le_max_left _ _
      linarith
  rw [intervalIntegral.integral_add (hρ.ii _ _) ((hr.lb_C.const_mul 2).ii _ _),
    intervalIntegral.integral_sub ((LB.const 2).ii _ _) ((hr.lb_A.const_mul 2).ii _ _),
    intervalIntegral.integral_const_mul 2 (r.A m), intervalIntegral.integral_const, smul_eq_mul, ← e1,
    ← e2] at h2
  rw [e, waste_eq hr]
  linarith

/-- Fact 1 (area). -/
theorem area (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) (hr : r.Valid hfun m) :
    mean m (r.H r.x) ≤ (1 - r.x) ^ 2 - r.waste m :=
  (mean_mono hm (hr.r2 r.x ⟨hr.x_nonneg, le_rfl⟩)).trans (one_sub_le hm h1 hr)

/-- `∫ (c₀ + c₁ t + c₂ t²) dt`. -/
theorem integral_quad (c0 c1 c2 a b : ℝ) : ∫ t in a..b, (c0 + c1 * t + c2 * t ^ 2) =
    c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3 := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun t => c0 * t + c1 / 2 * t ^ 2 + c2 / 3 * t ^ 3)
      (c0 + c1 * t + c2 * t ^ 2) t := by
    intro t _
    have := (((hasDerivAt_id' t).const_mul c0).fun_add ((hasDerivAt_pow 2 t).const_mul (c1 / 2))).fun_add
      ((hasDerivAt_pow 3 t).const_mul (c2 / 3))
    convert this using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((LB.of_cont (by fun_prop)).ii _ _)]
  ring

/-- The estimate in Lemma `A:few`: among all `0 ≤ ψ ≤ 1` with a given integral, `∫ t (1 - t) ψ` is not small. -/
theorem room {ψ : ℝ → ℝ} (hψ : LB ψ) (h0 : ∀ t, 0 ≤ ψ t) (h1 : ∀ t, ψ t ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) : 1 / 2 * (1 - 2 / 3 * x) * (∫ t in (0 : ℝ)..x, ψ t) ^ 2 ≤
      ∫ t in (0 : ℝ)..x, t * (1 - t) * ψ t := by
  -- above the level `μ` only `ψ ≥ 0` is used, below it only `ψ ≤ 1`
  have up : ∀ {w : ℝ → ℝ} (_ : LB w) (μ : ℝ) {a b : ℝ}, a ≤ b → (∀ t ∈ Ioo a b, μ ≤ w t) →
      μ * ∫ t in a..b, ψ t ≤ ∫ t in a..b, w t * ψ t := fun hw μ a b hab h => by
    rw [← intervalIntegral.integral_const_mul]
    exact (hψ.const_mul μ).mono (hw.mul hψ) hab fun t ht => mul_le_mul_of_nonneg_right (h t ht) (h0 t)
  have low : ∀ {w : ℝ → ℝ} (_ : LB w) (μ : ℝ) {a b : ℝ}, a ≤ b → (∀ t ∈ Ioo a b, w t ≤ μ) →
      μ * (∫ t in a..b, ψ t) - ∫ t in a..b, (μ - w t) ≤ ∫ t in a..b, w t * ψ t := fun hw μ a b hab h => by
    have hl := (LB.const μ).sub hw
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hψ.const_mul μ).ii _ _) (hl.ii _ _)]
    refine ((hψ.const_mul μ).sub hl).mono (hw.mul hψ) hab fun t ht => ?_
    have := mul_nonneg (sub_nonneg.2 (h t ht)) (sub_nonneg.2 (h1 t))
    linarith
  obtain ⟨I, hI⟩ : ∃ I, ∫ t in (0 : ℝ)..x, ψ t = I := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ intervalIntegral.integral_nonneg hx fun t _ => h0 t
  have hIx : I ≤ x := by
    have := hψ.mono (LB.const 1) hx fun t _ => h1 t
    simpa [hI] using this
  have hw1 : LB fun t : ℝ => t := LB.id
  have hw2 : LB fun t : ℝ => t * (x - t) := LB.of_cont (by fun_prop)
  -- the first part of the weight
  have p1 : I ^ 2 / 2 ≤ ∫ t in (0 : ℝ)..x, t * ψ t := by
    have a1 := low hw1 I hI0 fun t ht => ht.2.le
    have a2 := up hw1 I hIx fun t ht => ht.1.le
    have a3 := integral_quad I (-1) 0 0 I
    rw [show (fun t : ℝ => I + -1 * t + 0 * t ^ 2) = fun t => I - t by ext; ring] at a3
    have a4 := intervalIntegral.integral_add_adjacent_intervals (hψ.ii 0 I) (hψ.ii I x)
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hw1.mul hψ).ii 0 I) ((hw1.mul hψ).ii I x)]
    rw [hI] at a4
    rw [a3] at a1
    have a5 := congrArg (fun y => I * y) a4
    simp only [mul_add] at a5
    linarith
  -- the second part
  have p2 : x * I ^ 2 / 6 ≤ ∫ t in (0 : ℝ)..x, t * (x - t) * ψ t := by
    obtain ⟨μ, hμ⟩ : ∃ μ, I / 2 * (x - I / 2) = μ := ⟨_, rfl⟩
    have a1 := low hw2 μ (a := 0) (b := I / 2) (by linarith) fun t ht => by
      have := mul_nonneg (sub_nonneg.2 ht.2.le) (by linarith [ht.2] : 0 ≤ x - I / 2 - t)
      linarith
    have a2 := up hw2 μ (a := I / 2) (b := x - I / 2) (by linarith) fun t ht => by
      have := mul_nonneg (sub_nonneg.2 ht.1.le) (sub_nonneg.2 ht.2.le)
      linarith
    have a3 := low hw2 μ (a := x - I / 2) (b := x) (by linarith) fun t ht => by
      have := mul_nonneg (sub_nonneg.2 ht.1.le) (by linarith [ht.1] : 0 ≤ t - I / 2)
      linarith
    have q1 := integral_quad μ (-x) 1 0 (I / 2)
    have q2 := integral_quad μ (-x) 1 (x - I / 2) x
    rw [show (fun t : ℝ => μ + -x * t + 1 * t ^ 2) = fun t => μ - t * (x - t) by ext; ring] at q1 q2
    have a4 := intervalIntegral.integral_add_adjacent_intervals (hψ.ii 0 (I / 2)) (hψ.ii (I / 2) (x - I / 2))
    have a5 := intervalIntegral.integral_add_adjacent_intervals (hψ.ii 0 (x - I / 2)) (hψ.ii (x - I / 2) x)
    have hwψ := hw2.mul hψ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hwψ.ii 0 (x - I / 2)) (hwψ.ii (x - I / 2) x),
      ← intervalIntegral.integral_add_adjacent_intervals (hwψ.ii 0 (I / 2)) (hwψ.ii (I / 2) (x - I / 2))]
    rw [← a4, hI] at a5
    rw [q1] at a1
    rw [q2] at a3
    have a6 := congrArg (fun y => μ * y) a5
    simp only [mul_add] at a6
    have a7 : 0 ≤ (x - I) * I ^ 2 := mul_nonneg (sub_nonneg.2 hIx) (sq_nonneg I)
    have a8 : μ * I - (μ * (I / 2 - 0) + -x * ((I / 2) ^ 2 - 0 ^ 2) / 2 + 1 * ((I / 2) ^ 3 - 0 ^ 3) / 3) -
        (μ * (x - (x - I / 2)) + -x * (x ^ 2 - (x - I / 2) ^ 2) / 2 +
          1 * (x ^ 3 - (x - I / 2) ^ 3) / 3) = x * I ^ 2 / 4 - I ^ 3 / 12 := by rw [← hμ]; ring
    linarith
  have e : ∫ t in (0 : ℝ)..x, t * (1 - t) * ψ t =
      (1 - x) * (∫ t in (0 : ℝ)..x, t * ψ t) + ∫ t in (0 : ℝ)..x, t * (x - t) * ψ t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (((hw1.mul hψ).const_mul _).ii _ _) ((hw2.mul hψ).ii _ _)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have := mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 hx1)
  rw [e, hI]
  linarith

set_option linter.unusedVariables false in
/-- Fact 2 (room), Lemma `A:few`. -/
theorem few (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) (hr : r.Valid hfun m) (φ : Ω → ℝ)
    (h0 : ∀ ω, 0 ≤ φ ω) (hφ : ∀ ω, φ ω ≤ 1) :
    1 / 2 * (1 - 2 / 3 * r.x) * ip m (r.D m r.x) φ ^ 2 ≤ mean m φ := by
  have hk := hr.lb_comp_k φ
  have hρ := (hr.lb_rho lb_hfun).const_mul 2
  have h2 : ip m (r.free hfun m r.x) φ = ∫ t in (0 : ℝ)..r.x, 2 * r.rho hfun m t * φ (r.k t) :=
    hr.ip_density hm hρ φ r.x
  have h3 : ip m (r.free hfun m r.x) φ ≤ mean m φ := by
    rw [ip_comm]; exact ip_le_mean hm h0 hr.free_le_one
  have h4 := ((LB.of_cont (by fun_prop : Continuous fun t : ℝ => t * (1 - t))).mul hk).mono (hρ.mul hk)
    hr.x_nonneg fun t _ => by
      have a1 : hfun t ≤ r.rho hfun m t := le_max_right _ _
      have a2 : hfun t = t * (1 - t) / 2 := rfl
      exact mul_le_mul_of_nonneg_right (by linarith) (h0 _)
  rw [hr.ip_D hm φ]
  linarith [room hk (fun t => h0 _) (fun t => hφ _) hr.x_nonneg hr.x_le_one]

/-- Fact 2 with the constant `1/6`, solved for `⟨D, φ⟩`. -/
theorem le_sqrt_six (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) (hr : r.Valid hfun m) (φ : Ω → ℝ)
    (h0 : ∀ ω, 0 ≤ φ ω) (hφ : ∀ ω, φ ω ≤ 1) {c : ℝ} (hc : 0 ≤ c) (h : mean m φ ≤ c ^ 2) :
    ip m (r.D m r.x) φ ≤ √6 * c := by
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h2 := few hm h1 hr φ h0 hφ
  have h3 := mul_nonneg (sub_nonneg.2 hr.x_le_one) (sq_nonneg (ip m (r.D m r.x) φ))
  linarith

theorem mean_H_le (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) (hr : r.Valid hfun m) :
    mean m (r.H r.x) ≤ (1 - r.x) ^ 2 := by linarith [area hm h1 hr, waste_nonneg hm hr]

/-- Lemma `A:hits`, first part. -/
theorem mean_E_le (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) (hr : r.IsRow hfun m) {t : ℝ}
    (ht : t ∈ Ico 0 r.x) : mean m (r.E t) ≤ 1 - r.A m t / √6 := by
  obtain ⟨r', hv, hE, hG⟩ := hr.partner t ht
  have h2 : r.A m t ≤ √6 * (1 - r'.x) :=
    le_sqrt_six hm h1 (hr.restrict ⟨ht.1, ht.2.le⟩) (r.G t) (hr.G_nonneg t) (hr.G_le_one t)
      (sub_nonneg.2 hv.x_le_one) (hG ▸ mean_H_le hm h1 hv)
  have h3 : r.A m t / √6 ≤ 1 - r'.x := by rwa [div_le_iff₀' (by positivity)]
  rw [hE, mean_D hm hv]
  linarith

/-- `⟨u, φ⟩ = 2 ∫ ⟨E_t, φ⟩ dt`. -/
theorem ip_u (hr : r.Valid hfun m) (φ : Ω → ℝ) :
    ip m r.u φ = ∫ t in (0 : ℝ)..r.x, 2 * ip m (r.E t) φ := by
  have e : ip m r.u φ = ∑ ω, m ω * ∫ t in (0 : ℝ)..r.x, φ ω * (2 * r.E t ω) :=
    Finset.sum_congr rfl fun ω _ => by rw [intervalIntegral.integral_const_mul, u, mul_comm (φ ω)]
  rw [e, sum_integral fun ω => ((hr.lb_E ω).const_mul 2).const_mul (φ ω)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [ip, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mean_u_le (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) (hr : r.IsRow hfun m) :
    mean m r.u ≤ 2 * r.x - (r.x ^ 2 - r.waste m) / √6 := by
  have hv := hr.toValid
  have e := ip_u hv fun _ => 1
  have e1 : ∀ v : Ω → ℝ, ip m v (fun _ => 1) = mean m v := fun v => by simp [ip, mean]
  simp only [e1] at e
  have hl : LB fun t => 2 * mean m (r.E t) :=
    (LB.sum Finset.univ fun ω => (hv.lb_E ω).const_mul (m ω)).const_mul 2
  have hA : LB fun t => 2 / √6 * r.A m t := hv.lb_A.const_mul _
  have h2 := hl.mono ((LB.const 2).sub hA) hv.x_nonneg fun t ht => by
    have := mean_E_le hm h1 hr ⟨ht.1.le, ht.2⟩
    have e2 : 2 / √6 * r.A m t = 2 * (r.A m t / √6) := by ring
    rw [e2]
    linarith
  rw [intervalIntegral.integral_sub ((LB.const 2).ii _ _) (hA.ii _ _),
    intervalIntegral.integral_const_mul (2 / √6) (r.A m), intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  rw [e, waste_eq hv]
  have e3 : (r.x ^ 2 - (r.x ^ 2 - 2 * ∫ t in (0 : ℝ)..r.x, r.A m t)) / √6 =
      2 / √6 * ∫ t in (0 : ℝ)..r.x, r.A m t := by ring
  rw [e3]
  linarith

/-- Lemma `A:hits`, second part. -/
theorem S_le (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) {a b : Row Ω} (ha : a.IsRow hfun m)
    (hb : b.IsRow hfun m) : S m a b ≤ √6 * ((1 - a.x) + (1 - b.x)) := by
  have h2 := le_sqrt_six hm h1 ha.toValid (b.H b.x) (hb.H_nonneg _) (hb.H_le_one _)
    (sub_nonneg.2 hb.x_le_one) (mean_H_le hm h1 hb.toValid)
  have h3 := le_sqrt_six hm h1 hb.toValid (a.H a.x) (ha.H_nonneg _) (ha.H_le_one _)
    (sub_nonneg.2 ha.x_le_one) (mean_H_le hm h1 ha.toValid)
  unfold S
  linarith

set_option linter.unusedVariables false in
/-- Fact 3 (hits cost waste), Lemma `A:pay`. The densities `E_t` are replaced by `cut m φ E_t`, see `Row/Cut.lean`. -/
theorem pay (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) (hr : r.IsRow hfun m) (φ : Ω → ℝ)
    (h0 : ∀ ω, 0 ≤ φ ω) (hφ : ∀ ω, φ ω ≤ 1) : ip m r.u φ ^ 2 ≤ 28 * mean m φ * r.waste m := by
  have hv := hr.toValid
  let F : ℝ → Ω → ℝ := fun t => cut m φ (r.E t)
  let V : Ω → ℝ := fun ω => ∫ t in (0 : ℝ)..r.x, F t ω
  have hF : ∀ ω, LB fun t => F t ω := lb_cut hm h0 hv.lb_E hv.E_nonneg
  have hFF : ∀ ω, LB fun t => F t ω * ∫ s in (0 : ℝ)..t, F s ω := fun ω => (hF ω).mul ((hF ω).prim 0)
  -- the waste against the mean square of `V`
  have h2 : 9 / 28 * mean m (fun ω => φ ω * V ω ^ 2) ≤ r.waste m := by
    have e : mean m (fun ω => φ ω * V ω ^ 2) =
        2 * ∫ t in (0 : ℝ)..r.x, ∑ ω, m ω * (φ ω * (F t ω * ∫ s in (0 : ℝ)..t, F s ω)) := by
      rw [← sum_integral fun ω => (hFF ω).const_mul (φ ω), mean, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [intervalIntegral.integral_const_mul, ← (hF ω).two_mul_integral_prim]
      ring
    have hS : LB fun t => ∑ ω, m ω * (φ ω * (F t ω * ∫ s in (0 : ℝ)..t, F s ω)) :=
      LB.sum _ fun ω => ((hFF ω).const_mul (φ ω)).const_mul (m ω)
    have h3 := (hS.const_mul (9 / 28)).mono (LB.id.sub hv.lb_A) hv.x_nonneg fun t ht => by
      have hin : ∀ ω, LB fun s => φ ω * (F t ω * F s ω) := fun ω => ((hF ω).const_mul (F t ω)).const_mul _
      have hsum : LB fun s => ∑ ω, m ω * (φ ω * (F t ω * F s ω)) :=
        LB.sum _ fun ω => (hin ω).const_mul (m ω)
      rw [sub_A hm hv]
      have e1 : ∑ ω, m ω * (φ ω * (F t ω * ∫ s in (0 : ℝ)..t, F s ω)) =
          ∫ s in (0 : ℝ)..t, ∑ ω, m ω * (φ ω * (F t ω * F s ω)) := by
        rw [← sum_integral hin]
        exact Finset.sum_congr rfl fun ω _ => by simp only [intervalIntegral.integral_const_mul]
      rw [e1, ← intervalIntegral.integral_const_mul]
      refine (hsum.const_mul _).mono ((LB.const 1).sub (hv.lb_comp_k _)) ht.1.le fun s hs => ?_
      obtain ⟨r1, hv1, hE1, -⟩ := hr.partner t ⟨ht.1.le, ht.2⟩
      obtain ⟨r2, hv2, hE2, -⟩ := hr.partner s ⟨hs.1.le, hs.2.trans ht.2⟩
      have h4 := hr.r3 t ⟨ht.1.le, ht.2⟩ s ⟨hs.1.le, hs.2⟩
      have h5 := one_sub_exp_ge hm h0 hφ hv1 hv2
      rw [← hE1, ← hE2, ip_comm] at h5
      simp only [mean] at h5
      simp only [F]
      linarith
    rw [intervalIntegral.integral_const_mul] at h3
    rw [e, waste]
    linarith
  -- the mean of `V` against the hits
  have h3 : ip m V φ = 1 / 3 * ip m r.u φ := by
    have e : ip m V φ = ∑ ω, m ω * ∫ t in (0 : ℝ)..r.x, φ ω * F t ω :=
      Finset.sum_congr rfl fun ω _ => by rw [intervalIntegral.integral_const_mul, mul_comm (φ ω)]
    rw [e, sum_integral fun ω => (hF ω).const_mul (φ ω), ip_u hv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton r.x)] with t htx ht
    rw [uIoc_of_le hv.x_nonneg] at ht
    obtain ⟨r1, hv1, hE1, -⟩ := hr.partner t ⟨ht.1.le, lt_of_le_of_ne ht.2 htx⟩
    have h4 := (ip_cut hm h0 hφ hv1).1
    rw [← hE1] at h4
    have e2 : ∑ ω, m ω * (φ ω * F t ω) = ip m (cut m φ (r.E t)) φ :=
      Finset.sum_congr rfl fun ω _ => by rw [mul_comm (φ ω)]
    rw [e2, h4]
    ring
  have h4 := ip_sq_le hm h0 V
  have h5 := mul_le_mul_of_nonneg_left h2 (mean_nonneg hm h0)
  rw [h3] at h4
  linarith

theorem pay' (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) (hr : r.IsRow hfun m) {z : ℝ} (hz : 0 < z) :
    mean m (fun ω => max (z * r.u ω - 7 * z ^ 2) 0) ≤ r.waste m := by
  let φ : Ω → ℝ := fun ω => if 7 * z < r.u ω then 1 else 0
  have h0 : ∀ ω, 0 ≤ φ ω := fun ω => by simp only [φ]; split_ifs <;> norm_num
  have h2 : ∀ ω, φ ω ≤ 1 := fun ω => by simp only [φ]; split_ifs <;> norm_num
  have h3 := pay hm h1 hr φ h0 h2
  have hw := waste_nonneg hm hr.toValid
  have e : mean m (fun ω => max (z * r.u ω - 7 * z ^ 2) 0) = z * ip m r.u φ - 7 * z ^ 2 * mean m φ := by
    simp only [mean, ip, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [φ]
    split_ifs with h
    · rw [max_eq_left (by nlinarith)]; ring
    · rw [max_eq_right (by nlinarith)]; ring
  rw [e]
  rcases (mean_nonneg hm h0).eq_or_lt with hN | hN
  · rw [← hN] at h3 ⊢
    have : ip m r.u φ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    rw [this]
    linarith
  · have h4 := sq_nonneg (ip m r.u φ - 14 * z * mean m φ)
    have h5 : 28 * mean m φ * (z * ip m r.u φ - 7 * z ^ 2 * mean m φ) ≤ 28 * mean m φ * r.waste m := by
      linarith
    exact le_of_mul_le_mul_left h5 (by positivity)

/-- Fact 4 (no double use), Lemma `A:coup`, before the integration over the plays of `a`. -/
theorem coupling {a b : Row Ω} (hb : b.Valid hfun m) (hc : Closes m a b) {t : ℝ}
    (ht : t ∈ Ico 0 a.x) :
    b.H b.x (a.k t) * (2 * ip m (b.D m b.x) (a.E t)) ≤ Real.negMulLog (b.H b.x (a.k t)) := by
  have h1 := hc t ht
  rcases (hb.H_nonneg b.x (a.k t)).eq_or_lt with h | h
  · rw [← h]; simp
  · have h2 := (Real.log_le_iff_le_exp h).2 h1
    have h3 := mul_le_mul_of_nonneg_left h2 h.le
    rw [Real.negMulLog]
    linarith

/-- Lemma `A:cor`: one row is nearly played out, the other is not. The numbers are in `Row/Corner.lean`. -/
theorem corner (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) {a b : Row Ω} (ha : a.IsRow hfun m)
    (hb : b.IsRow hfun m)
    (hxy : (1 - a.x ≤ 1 / 100 ∧ b.x ≤ 1 / 100) ∨ (b.x ≤ 9 / 10 ∧ 1 - a.x ≤ b.x / 10)) :
    max (hfun a.x) (hfun b.x) + min ((1 - a.x) ^ 2 / 2) ((1 - a.x) / 50) ≤ 1 - S m a b := by
  have va := ha.toValid
  have vb := hb.toValid
  have hx := va.x_nonneg
  have hD := Valid.D_nonneg (r := a) hm hx
  have hD' := Valid.D_nonneg (r := b) hm vb.x_nonneg
  have hf := va.H_nonneg a.x
  have hf' := vb.H_nonneg b.x
  have hΔ := waste_nonneg hm va
  -- `φ ≤ 1 - f'` with mean `2 y - y²`
  obtain ⟨N, hN⟩ : ∃ N, mean m (fun ω => 1 - b.H b.x ω) = N := ⟨_, rfl⟩
  have hNe : N = 1 - mean m (b.H b.x) := by
    rw [← hN]; simp only [mean, mul_sub, mul_one, Finset.sum_sub_distrib, h1]
  have hκ : 2 * b.x - b.x ^ 2 ≤ N := by linarith [mean_H_le hm h1 vb]
  have hκ0 : 0 ≤ 2 * b.x - b.x ^ 2 := by nlinarith [vb.x_nonneg, vb.x_le_one]
  obtain ⟨c, hc0, hc1, hcN⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ c * N = 2 * b.x - b.x ^ 2 := by
    refine ⟨(2 * b.x - b.x ^ 2) / N, div_nonneg hκ0 (hκ0.trans hκ), div_le_one_of_le₀ hκ (hκ0.trans hκ), ?_⟩
    rcases (hκ0.trans hκ).eq_or_lt with h | h
    · rw [← h]; linarith
    · exact div_mul_cancel₀ _ h.ne'
  let φ : Ω → ℝ := fun ω => c * (1 - b.H b.x ω)
  have hg : ∀ ω, 0 ≤ 1 - b.H b.x ω := fun ω => sub_nonneg.2 (vb.H_le_one _ ω)
  have h0 : ∀ ω, 0 ≤ φ ω := fun ω => mul_nonneg hc0 (hg ω)
  have hφg : ∀ ω, φ ω ≤ 1 - b.H b.x ω := fun ω => mul_le_of_le_one_left (hg ω) hc1
  have hφ : ∀ ω, φ ω ≤ 1 := fun ω => (hφg ω).trans (by linarith [hf' ω])
  have hφm : mean m φ = 2 * b.x - b.x ^ 2 := by
    rw [← hcN, ← hN, mean, mean, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  -- every free claim needs at least half a play
  have hfree : ∀ ω, a.free hfun m a.x ω ≤ 2 * a.D m a.x ω := fun ω => by
    rw [free, D, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
    refine div_le_div_of_nonneg_right ((va.lb_ite_mul ((va.lb_rho lb_hfun).const_mul 2) ω).mono
      ((va.lb_ite ω).const_mul 2) hx fun t ht => ?_) (hm ω).le
    split_ifs
    · linarith [va.rho_le_one hm ht.1.le]
    · simp
  have hhits : ∀ ω, a.hits a.x ω ≤ a.u ω := fun ω =>
    (((va.lb_E ω).const_mul 2).mul (va.lb_H ω)).mono ((va.lb_E ω).const_mul 2) hx fun t _ =>
      mul_le_of_le_one_right (mul_nonneg zero_le_two (va.E_nonneg t ω)) (va.H_le_one t ω)
  have h2 : 2 * b.x - b.x ^ 2 - ((1 - a.x) ^ 2 - a.waste m) - ip m a.u φ ≤
      2 * (1 - (1 - a.x) - ip m (a.D m a.x) (b.H b.x)) := by
    have e1 : 2 * (1 - (1 - a.x) - ip m (a.D m a.x) (b.H b.x)) =
        ∑ ω, m ω * (2 * a.D m a.x ω * (1 - b.H b.x ω)) := by
      have e2 : 1 - (1 - a.x) = mean m (a.D m a.x) := by rw [mean_D hm va]; ring
      rw [e2, mean, ip, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    have h3 := one_sub_le hm h1 va
    have h4 : mean m φ - mean m (fun ω => 1 - a.free hfun m a.x ω - a.hits a.x ω) - ip m a.u φ ≤
        ∑ ω, m ω * (2 * a.D m a.x ω * (1 - b.H b.x ω)) := by
      rw [mean, mean, ip, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← mul_sub, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hm ω).le
      have a1 : 0 ≤ 1 - a.free hfun m a.x ω - a.hits a.x ω := by
        linarith [va.r2 a.x ⟨hx, le_rfl⟩ ω, hf ω]
      have a2 := mul_nonneg a1 (sub_nonneg.2 (hφ ω))
      have a3 := mul_le_mul_of_nonneg_right (hhits ω) (h0 ω)
      have a4 := mul_le_mul_of_nonneg_right (hfree ω) (h0 ω)
      have a5 := mul_le_mul_of_nonneg_left (hφg ω) (mul_nonneg zero_le_two (hD ω))
      linarith
    rw [hφm] at h4
    linarith
  have h3 := pay hm h1 ha φ h0 hφ
  rw [hφm] at h3
  have h4 := few hm h1 vb (a.H a.x) hf (va.H_le_one _)
  have h5 := area hm h1 va
  have h6 : 0 ≤ mean m (a.H a.x) := mean_nonneg hm hf
  have hP := ip_le_mean hm hD (vb.H_le_one b.x)
  have hQ := ip_le_mean hm hD' (va.H_le_one a.x)
  rw [mean_D hm va] at hP
  rw [mean_D hm vb] at hQ
  have := corner_num (sub_nonneg.2 va.x_le_one) vb.x_nonneg hΔ (by linarith) hxy (by linarith) hQ h3 h2
    (by linarith)
  rwa [sub_sub_cancel] at this

end TriangleGame.Row
