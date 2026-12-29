module

public import TriangleGame.Row.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tools for rows

Measurable, locally bounded functions of the level, the exchange of the mean over `Ω` with the integral over the
levels, and the elementary properties of the functions `D`, `A`, `C`, `ρ` of a row.
-/

@[expose] public section

open MeasureTheory Set

namespace TriangleGame

/-- Measurable and bounded on every bounded interval. All functions of the level in this proof are of this kind. -/
structure LB (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bdd : ∀ R, ∃ B, ∀ t, |t| ≤ R → |f t| ≤ B

namespace LB

variable {f g : ℝ → ℝ}

theorem ii (hf : LB f) (a b : ℝ) : IntervalIntegrable f volume a b := by
  obtain ⟨B, hB⟩ := hf.bdd (max |a| |b|)
  refine (intervalIntegrable_const (c := B)).mono_fun' hf.meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  refine hB t ?_
  rcases mem_uIoc.1 ht with h | h
  · exact abs_le_max_abs_abs h.1.le h.2
  · rw [max_comm]; exact abs_le_max_abs_abs h.1.le h.2

theorem of_bdd (hf : Measurable f) (B : ℝ) (h : ∀ t, |f t| ≤ B) : LB f := ⟨hf, fun _ => ⟨B, fun t _ => h t⟩⟩

theorem of_cont (hf : Continuous f) : LB f := by
  refine ⟨hf.measurable, fun R => ?_⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B, fun t ht => hB t (abs_le.1 ht)⟩

theorem const (c : ℝ) : LB fun _ => c := of_cont continuous_const

theorem id : LB fun t => t := of_cont continuous_id

theorem add (hf : LB f) (hg : LB g) : LB fun t => f t + g t := by
  refine ⟨hf.meas.add hg.meas, fun R => ?_⟩
  obtain ⟨B, hB⟩ := hf.bdd R
  obtain ⟨B', hB'⟩ := hg.bdd R
  exact ⟨B + B', fun t ht => (abs_add_le _ _).trans (add_le_add (hB t ht) (hB' t ht))⟩

theorem mul (hf : LB f) (hg : LB g) : LB fun t => f t * g t := by
  refine ⟨hf.meas.mul hg.meas, fun R => ?_⟩
  obtain ⟨B, hB⟩ := hf.bdd R
  obtain ⟨B', hB'⟩ := hg.bdd R
  refine ⟨B * B', fun t ht => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB t ht) (hB' t ht) (abs_nonneg _) ((abs_nonneg _).trans (hB t ht))

theorem const_mul (c : ℝ) (hf : LB f) : LB fun t => c * f t := (const c).mul hf

theorem sub (hf : LB f) (hg : LB g) : LB fun t => f t - g t := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i, LB (F i)) :
    LB fun t => ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem max (hf : LB f) (hg : LB g) : LB fun t => max (f t) (g t) := by
  refine ⟨hf.meas.max hg.meas, fun R => ?_⟩
  obtain ⟨B, hB⟩ := hf.bdd R
  obtain ⟨B', hB'⟩ := hg.bdd R
  exact ⟨Max.max B B', fun t ht => abs_max_le_max_abs_abs.trans (max_le_max (hB t ht) (hB' t ht))⟩

theorem prim_cont (hf : LB f) (a : ℝ) : Continuous fun t => ∫ s in a..t, f s :=
  intervalIntegral.continuous_primitive (fun a b => hf.ii a b) a

theorem prim (hf : LB f) (a : ℝ) : LB fun t => ∫ s in a..t, f s := of_cont (hf.prim_cont a)

/-- Monotonicity of the integral; the inequality is needed in the open interval only. -/
theorem mono (hf : LB f) (hg : LB g) {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, f t ≤ g t) :
    ∫ t in a..b, f t ≤ ∫ t in a..b, g t :=
  intervalIntegral.integral_mono_on_of_le_Ioo hab (hf.ii a b) (hg.ii a b) h

/-- `2 ∫∫_{s<t} f(s) f(t) = (∫ f)²`. -/
theorem two_mul_integral_prim (hf : LB f) (x : ℝ) :
    2 * ∫ t in (0 : ℝ)..x, f t * ∫ s in (0 : ℝ)..t, f s = (∫ t in (0 : ℝ)..x, f t) ^ 2 := by
  have hac := (hf.ii 0 x).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have h1 := hac.integral_deriv_mul_eq_sub hac
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at h1
  rw [sq, ← h1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hf.ii 0 x).ae_hasDerivAt_integral] with t ht htx
  rw [(ht (uIoc_subset_uIcc htx) 0 left_mem_uIcc).deriv]
  ring

end LB

variable {Ω : Type*} [Fintype Ω] {m : Ω → ℝ}

theorem ip_comm (u v : Ω → ℝ) : ip m u v = ip m v u :=
  Finset.sum_congr rfl fun _ _ => by rw [mul_comm (u _)]

theorem ip_nonneg (hm : ∀ ω, 0 < m ω) {u v : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω) (hv : ∀ ω, 0 ≤ v ω) :
    0 ≤ ip m u v := Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω).le (mul_nonneg (hu ω) (hv ω))

theorem mean_nonneg (hm : ∀ ω, 0 < m ω) {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω) : 0 ≤ mean m u :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω).le (hu ω)

theorem mean_mono (hm : ∀ ω, 0 < m ω) {u v : Ω → ℝ} (h : ∀ ω, u ω ≤ v ω) : mean m u ≤ mean m v :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hm ω).le

theorem ip_mono (hm : ∀ ω, 0 < m ω) {u v u' v' : Ω → ℝ} (h : ∀ ω, u ω * v ω ≤ u' ω * v' ω) :
    ip m u v ≤ ip m u' v' :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hm ω).le

theorem ip_le_mean (hm : ∀ ω, 0 < m ω) {u v : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω) (hv : ∀ ω, v ω ≤ 1) :
    ip m u v ≤ mean m u :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hu ω) (hv ω)) (hm ω).le

/-- The Cauchy-Schwarz inequality with a weight `φ`. -/
theorem ip_sq_le (hm : ∀ ω, 0 < m ω) {φ : Ω → ℝ} (hφ : ∀ ω, 0 ≤ φ ω) (u : Ω → ℝ) :
    ip m u φ ^ 2 ≤ mean m φ * mean m fun ω => φ ω * u ω ^ 2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ω _ => mul_nonneg (hm ω).le (hφ ω))
    (fun ω _ => mul_nonneg (hm ω).le (mul_nonneg (hφ ω) (sq_nonneg _))) fun ω _ => (by ring : _ = _).le

theorem lb_ip {u v : ℝ → Ω → ℝ} (hu : ∀ ω, LB fun t => u t ω) (hv : ∀ ω, LB fun t => v t ω) :
    LB fun t => ip m (u t) (v t) := LB.sum _ fun ω => ((hu ω).mul (hv ω)).const_mul (m ω)

/-- The mean of an integral is the integral of the mean. -/
theorem sum_integral {F : Ω → ℝ → ℝ} (hF : ∀ ω, LB (F ω)) (a b : ℝ) :
    ∑ ω, m ω * ∫ t in a..b, F ω t = ∫ t in a..b, ∑ ω, m ω * F ω t := by
  rw [intervalIntegral.integral_finsetSum fun ω _ => ((hF ω).const_mul (m ω)).ii a b]
  exact Finset.sum_congr rfl fun ω _ => (intervalIntegral.integral_const_mul _ _).symm

theorem hfun_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ hfun t := by
  unfold hfun; have := mul_nonneg h0 (sub_nonneg.2 h1); linarith

theorem hfun_le_one (t : ℝ) : hfun t ≤ 1 := by unfold hfun; nlinarith [sq_nonneg (t - 1 / 2)]

theorem lb_hfun : LB hfun := LB.of_cont (by unfold hfun; fun_prop)

namespace Row

variable [DecidableEq Ω] {h : ℝ → ℝ} {r : Row Ω}

namespace Valid

theorem lb_ite (hr : r.Valid h m) (ω : Ω) : LB fun t => if r.k t = ω then (1 : ℝ) else 0 :=
  LB.of_bdd (Measurable.ite (hr.meas_k ω) measurable_const measurable_const) 1 fun t => by
    split_ifs <;> simp

theorem lb_comp_k (hr : r.Valid h m) (φ : Ω → ℝ) : LB fun t => φ (r.k t) := by
  have := LB.sum Finset.univ fun ω => (hr.lb_ite ω).const_mul (φ ω)
  simpa using this

theorem lb_E (hr : r.Valid h m) (ω : Ω) : LB fun t => r.E t ω := by
  obtain ⟨B, hB⟩ := hr.E_bdd
  exact LB.of_bdd (hr.meas_E ω) B fun t => by rw [abs_of_nonneg (hr.E_nonneg t ω)]; exact hB t ω

theorem lb_G (hr : r.Valid h m) (ω : Ω) : LB fun t => r.G t ω :=
  LB.of_bdd (hr.meas_G ω) 1 fun t => by rw [abs_of_nonneg (hr.G_nonneg t ω)]; exact hr.G_le_one t ω

theorem lb_H (hr : r.Valid h m) (ω : Ω) : LB fun t => r.H t ω :=
  LB.of_bdd (hr.meas_H ω) 1 fun t => by rw [abs_of_nonneg (hr.H_nonneg t ω)]; exact hr.H_le_one t ω

theorem lb_D (hr : r.Valid h m) (ω : Ω) : LB fun t => r.D m t ω := by
  unfold D
  simpa [div_eq_mul_inv] using ((hr.lb_ite ω).prim 0).mul (LB.const (m ω)⁻¹)

theorem lb_A (hr : r.Valid h m) : LB (r.A m) := lb_ip hr.lb_D hr.lb_G

theorem lb_C (hr : r.Valid h m) : LB (r.C m) := lb_ip hr.lb_E hr.lb_H

theorem lb_rho (hh : LB h) (hr : r.Valid h m) : LB (r.rho h m) :=
  (((LB.const 1).sub hr.lb_A).sub hr.lb_C).max hh

theorem lb_ite_mul (hr : r.Valid h m) {w : ℝ → ℝ} (hw : LB w) (ω : Ω) :
    LB fun t => if r.k t = ω then w t else 0 := by
  simpa using (hr.lb_ite ω).mul hw

/-- A density of plays with the weight `w`, integrated over `Ω`. -/
theorem ip_density (hm : ∀ ω, 0 < m ω) (hr : r.Valid h m) {w : ℝ → ℝ} (hw : LB w) (φ : Ω → ℝ) (t : ℝ) :
    ip m (fun ω => (∫ s in (0 : ℝ)..t, if r.k s = ω then w s else 0) / m ω) φ =
      ∫ s in (0 : ℝ)..t, w s * φ (r.k s) := by
  have h1 : ip m (fun ω => (∫ s in (0 : ℝ)..t, if r.k s = ω then w s else 0) / m ω) φ =
      ∑ ω, φ ω * ∫ s in (0 : ℝ)..t, if r.k s = ω then w s else 0 :=
    Finset.sum_congr rfl fun ω _ => by have := (hm ω).ne'; field_simp
  rw [h1, sum_integral fun ω => hr.lb_ite_mul hw ω]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [mul_comm]

theorem ip_D (hm : ∀ ω, 0 < m ω) (hr : r.Valid h m) (φ : Ω → ℝ) (t : ℝ) :
    ip m (r.D m t) φ = ∫ s in (0 : ℝ)..t, φ (r.k s) := by
  have := hr.ip_density hm (LB.const 1) φ t
  simp only [one_mul] at this
  exact this

omit [Fintype Ω] in
theorem D_nonneg (hm : ∀ ω, 0 < m ω) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) : 0 ≤ r.D m t ω :=
  div_nonneg (intervalIntegral.integral_nonneg ht fun s _ => by split_ifs <;> simp) (hm ω).le

theorem A_nonneg (hm : ∀ ω, 0 < m ω) (hr : r.Valid h m) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ r.A m t :=
  ip_nonneg hm (D_nonneg hm ht) (hr.G_nonneg t)

theorem C_nonneg (hm : ∀ ω, 0 < m ω) (hr : r.Valid h m) (t : ℝ) : 0 ≤ r.C m t :=
  ip_nonneg hm (hr.E_nonneg t) (hr.H_nonneg t)

theorem hits_nonneg (hr : r.Valid h m) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) : 0 ≤ r.hits t ω :=
  intervalIntegral.integral_nonneg ht fun s _ =>
    mul_nonneg (mul_nonneg zero_le_two (hr.E_nonneg s ω)) (hr.H_nonneg s ω)

theorem rho_le_one (hm : ∀ ω, 0 < m ω) (hr : r.Valid hfun m) {t : ℝ} (ht : 0 ≤ t) :
    r.rho hfun m t ≤ 1 :=
  max_le (by linarith [hr.A_nonneg hm ht, hr.C_nonneg hm t]) (hfun_le_one t)

theorem free_le_one (hr : r.Valid h m) (ω : Ω) : r.free h m r.x ω ≤ 1 := by
  have := hr.r2 r.x ⟨hr.x_nonneg, le_rfl⟩ ω
  linarith [hr.hits_nonneg hr.x_nonneg ω, hr.H_nonneg r.x ω]

/-- A row that is stopped earlier is a row. -/
theorem restrict (hr : r.Valid h m) {t : ℝ} (ht : t ∈ Icc 0 r.x) : ({ r with x := t } : Row Ω).Valid h m where
  x_nonneg := ht.1
  x_le_one := ht.2.trans hr.x_le_one
  meas_k := hr.meas_k
  meas_E := hr.meas_E
  meas_G := hr.meas_G
  meas_H := hr.meas_H
  E_nonneg := hr.E_nonneg
  E_bdd := hr.E_bdd
  G_nonneg := hr.G_nonneg
  G_le_one := hr.G_le_one
  H_nonneg := hr.H_nonneg
  H_le_one := hr.H_le_one
  H_anti ω := (hr.H_anti ω).mono (Icc_subset_Icc_right ht.2)
  r2 s hs ω := hr.r2 s ⟨hs.1, hs.2.trans ht.2⟩ ω

end Valid

end Row

end TriangleGame
