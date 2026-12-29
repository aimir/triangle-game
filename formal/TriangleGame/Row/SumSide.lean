module

public import TriangleGame.Row.SumTools

/-!
# The sum for one of the two rows (Appendix `A:dual`, the normalisation and Steps 1-3)
-/

@[expose] public section

open MeasureTheory Set

namespace TriangleGame.Row

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The factor of the normalisation: `ρ_t + θ_t C_t = 1 - A_t`. -/
noncomputable def th (m : Ω → ℝ) (r : Row Ω) (t : ℝ) : ℝ :=
  max 0 (min 1 ((1 - r.A m t - r.rho hfun m t) / r.C m t))

/-- `∫_0^t 2 l_s E_s H^s ds`: the hits up to level `t`, counted with a factor `l`. -/
noncomputable def cl (r : Row Ω) (l : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..t, 2 * l s * r.E s ω * r.H s ω

/-- `f + ε`: what is missing to `1` after the normalisation, if we count free claims and hits. -/
noncomputable def fn (m : Ω → ℝ) (r : Row Ω) (ω : Ω) : ℝ :=
  1 - r.free hfun m r.x ω - r.cl (r.th m) r.x ω

variable {m : Ω → ℝ} {r : Row Ω}

namespace Valid

theorem nice_E (hr : r.Valid hfun m) (ω : Ω) : Nice r.x fun t => r.E t ω := by
  obtain ⟨B, hB⟩ := hr.E_bdd
  exact ⟨hr.meas_E ω, B, fun t _ => by rw [abs_of_nonneg (hr.E_nonneg t ω)]; exact hB t ω⟩

theorem nice_H (hr : r.Valid hfun m) (ω : Ω) : Nice r.x fun t => r.H t ω :=
  ⟨hr.meas_H ω, 1, fun t _ => by rw [abs_of_nonneg (hr.H_nonneg t ω)]; exact hr.H_le_one t ω⟩

theorem nice_G (hr : r.Valid hfun m) (ω : Ω) : Nice r.x fun t => r.G t ω :=
  ⟨hr.meas_G ω, 1, fun t _ => by rw [abs_of_nonneg (hr.G_nonneg t ω)]; exact hr.G_le_one t ω⟩

theorem nice_D (hr : r.Valid hfun m) (ω : Ω) : Nice r.x fun t => r.D m t ω := by
  refine Nice.of_continuous ?_
  refine (intervalIntegral.continuous_primitive (fun a b => ?_) 0).div_const _
  have hm : Measurable fun s => if r.k s = ω then (1 : ℝ) else 0 :=
    Measurable.ite (hr.meas_k ω) measurable_const measurable_const
  have hb : ∀ s, |if r.k s = ω then (1 : ℝ) else 0| ≤ 1 := fun s => by split_ifs <;> simp
  rcases le_total a b with h | h
  · exact SumUp.intervalIntegrable_of_bdd h hm fun s _ => hb s
  · exact (SumUp.intervalIntegrable_of_bdd h hm fun s _ => hb s).symm

theorem nice_A (hr : r.Valid hfun m) : Nice r.x (r.A m) :=
  Nice.sum _ fun ω => (Nice.const _).mul ((hr.nice_D ω).mul (hr.nice_G ω))

theorem nice_C (hr : r.Valid hfun m) : Nice r.x (r.C m) :=
  Nice.sum _ fun ω => (Nice.const _).mul ((hr.nice_E ω).mul (hr.nice_H ω))

theorem nice_rho (hr : r.Valid hfun m) : Nice r.x (r.rho hfun m) :=
  (((Nice.const 1).sub hr.nice_A).sub hr.nice_C).max
    (Nice.of_continuous (by unfold hfun; fun_prop))

theorem nice_th (hr : r.Valid hfun m) : Nice r.x (r.th m) := by
  refine ⟨?_, 1, fun t _ => ?_⟩
  · exact measurable_const.max (measurable_const.min
      (((measurable_const.sub hr.nice_A.1).sub hr.nice_rho.1).div hr.nice_C.1))
  · rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)

theorem nice_cl (hr : r.Valid hfun m) {l : ℝ → ℝ} (hl : Nice r.x l) (ω : Ω) :
    Nice r.x fun s => 2 * l s * r.E s ω * r.H s ω :=
  (((Nice.const 2).mul hl).mul (hr.nice_E ω)).mul (hr.nice_H ω)

end Valid

namespace SumUp

theorem th_nonneg (t : ℝ) : 0 ≤ r.th m t := le_max_left _ _

theorem th_le_one (t : ℝ) : r.th m t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem hfun_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ hfun t := by
  unfold hfun; nlinarith

theorem hfun_le {t : ℝ} (h1 : t ≤ 1) : hfun t ≤ 1 - t := by
  unfold hfun; nlinarith

section

variable (hm : ∀ ω, 0 < m ω) (hr : r.Valid hfun m)
include hm hr

theorem C_nonneg (t : ℝ) : 0 ≤ r.C m t :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω).le (mul_nonneg (hr.E_nonneg t ω) (hr.H_nonneg t ω))

theorem rho_le {t : ℝ} (ht : t ∈ Icc 0 r.x) : r.rho hfun m t ≤ 1 - r.A m t := by
  refine max_le (by linarith [C_nonneg hm hr t]) ?_
  linarith [hfun_le (ht.2.trans hr.x_le_one), A_le hm hr ht.1]

/-- The normalisation. -/
theorem th_mul_C {t : ℝ} (ht : t ∈ Icc 0 r.x) :
    r.th m t * r.C m t = 1 - r.A m t - r.rho hfun m t := by
  have h1 := rho_le hm hr ht
  have h2 : 1 - r.A m t - r.C m t ≤ r.rho hfun m t := le_max_left _ _
  rcases (C_nonneg hm hr t).eq_or_lt with h | h
  · rw [← h, mul_zero]; rw [← h] at h2; linarith
  · have h3 : 0 ≤ (1 - r.A m t - r.rho hfun m t) / r.C m t := div_nonneg (by linarith) h.le
    have h4 : (1 - r.A m t - r.rho hfun m t) / r.C m t ≤ 1 := by
      rw [div_le_one h]; linarith
    rw [th, min_eq_right h4, max_eq_right h3, div_mul_cancel₀ _ h.ne']

theorem rho_mem {t : ℝ} (ht : t ∈ Icc 0 r.x) : hfun t ≤ r.rho hfun m t ∧ r.rho hfun m t ≤ 1 := by
  refine ⟨le_max_right _ _, (rho_le hm hr ht).trans ?_⟩
  have : 0 ≤ r.A m t := by
    refine Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω).le (mul_nonneg ?_ (hr.G_nonneg t ω))
    refine div_nonneg (intervalIntegral.integral_nonneg ht.1 fun s _ => ?_) (hm ω).le
    split_ifs <;> simp
  linarith

theorem free_nonneg {t : ℝ} (ht : t ∈ Icc 0 r.x) (ω : Ω) : 0 ≤ r.free hfun m t ω := by
  refine div_nonneg (intervalIntegral.integral_nonneg ht.1 fun s hs => ?_) (hm ω).le
  have hs' : s ∈ Icc 0 r.x := ⟨hs.1, hs.2.trans ht.2⟩
  have := (hfun_nonneg hs'.1 (hs'.2.trans hr.x_le_one)).trans (rho_mem hm hr hs').1
  split_ifs <;> linarith

end

theorem cl_mono (hr : r.Valid hfun m) {l l' : ℝ → ℝ} (hl : Nice r.x l) (hl' : Nice r.x l')
    (h : ∀ t, l t ≤ l' t) {t : ℝ} (ht : t ∈ Icc 0 r.x) (ω : Ω) : r.cl l t ω ≤ r.cl l' t ω := by
  refine intervalIntegral.integral_mono_on ht.1 ((hr.nice_cl hl ω).ii ht)
    ((hr.nice_cl hl' ω).ii ht) fun s _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [h s])
    (hr.E_nonneg s ω)) (hr.H_nonneg s ω)

theorem cl_nonneg (hr : r.Valid hfun m) {l : ℝ → ℝ} (h : ∀ t, 0 ≤ l t) {t : ℝ}
    (ht : t ∈ Icc 0 r.x) (ω : Ω) : 0 ≤ r.cl l t ω :=
  intervalIntegral.integral_nonneg ht.1 fun s _ =>
    mul_nonneg (mul_nonneg (by linarith [h s]) (hr.E_nonneg s ω)) (hr.H_nonneg s ω)

omit [Fintype Ω] [DecidableEq Ω] in
theorem cl_one (t : ℝ) (ω : Ω) : r.cl (fun _ => 1) t ω = r.hits t ω := by
  simp [cl, hits]

/-- `U ≤ u` and `V ≤ v`, before taking logarithms. -/
theorem exp_le_cl (hm : ∀ ω, 0 < m ω) (hr : r.Valid hfun m) {l : ℝ → ℝ} (hl : Nice r.x l)
    (h0 : ∀ t, 0 ≤ l t) (h1 : ∀ t, l t ≤ 1) (ω : Ω) :
    Real.exp (-∫ s in (0 : ℝ)..r.x, 2 * l s * r.E s ω) ≤ 1 - r.cl l r.x ω := by
  obtain ⟨B, hB⟩ := hr.E_bdd
  refine exp_neg_le_one_sub (B := 2 * B) hr.x_nonneg ((measurable_const.mul hl.1).mul (hr.meas_E ω))
    (hr.meas_H ω) (fun t => mul_nonneg (by linarith [h0 t]) (hr.E_nonneg t ω)) (fun t => ?_)
    (fun t _ => hr.H_nonneg t ω) fun t ht => ?_
  · have h2 := mul_le_mul_of_nonneg_right (h1 t) (hr.E_nonneg t ω)
    linarith [hB t ω]
  · have h2 := hr.r2 t ht ω
    have h3 := cl_mono hr hl (Nice.const 1) h1 ht ω
    rw [cl_one] at h3
    have h4 := free_nonneg hm hr ht ω
    simp only [cl] at h3
    linarith

theorem sum_cl (hr : r.Valid hfun m) {l : ℝ → ℝ} (hl : Nice r.x l) :
    ∑ ω, m ω * r.cl l r.x ω = ∫ t in (0 : ℝ)..r.x, 2 * (l t * r.C m t) := by
  have hx : r.x ∈ Icc 0 r.x := ⟨hr.x_nonneg, le_rfl⟩
  simp only [cl, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [C, ip, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  · exact fun ω _ => ((Nice.const _).mul (hr.nice_cl hl ω)).ii hx

theorem sum_free (hm : ∀ ω, 0 < m ω) (hr : r.Valid hfun m) (w : Ω → ℝ) :
    ∑ ω, m ω * (w ω * r.free hfun m r.x ω) =
      ∫ t in (0 : ℝ)..r.x, 2 * r.rho hfun m t * w (r.k t) := by
  have hx : r.x ∈ Icc 0 r.x := ⟨hr.x_nonneg, le_rfl⟩
  have h : ∀ ω, m ω * (w ω * r.free hfun m r.x ω) =
      ∫ t in (0 : ℝ)..r.x, w ω * (if r.k t = ω then 2 * r.rho hfun m t else 0) := fun ω => by
    rw [intervalIntegral.integral_const_mul, free]
    have := (hm ω).ne'
    field_simp
  simp only [h]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    simp [mul_comm]
  · intro ω _
    refine ((Nice.const _).mul (?_ : Nice r.x _)).ii hx
    have h2 := (nice_comp hr.meas_k r.x fun ω' => if ω' = ω then (1 : ℝ) else 0).mul
      ((Nice.const 2).mul hr.nice_rho)
    simpa using h2

end SumUp

end TriangleGame.Row
