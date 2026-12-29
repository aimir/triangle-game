module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TriangleGame.Board.RepValid

/-!
# From approximate rows to rows: the bound `x ≤ 1 - ζ` for the level, and (R1)-(R3)
-/

@[expose] public section

open Finset MeasureTheory TriangleGame.Steps

namespace TriangleGame.Rep.Hyp

variable {κ : Type} [Fintype κ] {s : Sys κ} {b ν θ : ℝ} {h hb : ℝ → ℝ} {β C₀ η ζ q ε : ℝ}
  (P : Hyp s b ν θ h hb β C₀ η ζ q ε) {a : Option κ} {i₀ n : ℕ} {c : ℕ → κ × ℕ × ℕ} {f : Option κ → ℝ}

omit [Fintype κ] in
theorem measurable_ix : Measurable (ix s n c a) := measurable_idx

omit [Fintype κ] in
theorem meas_k (ω : Option κ) : MeasurableSet {t | (mkRow s b ν θ n c a f).k t = ω} :=
  measurable_ix (s := s) (n := n) (c := c) (a := a)
    (MeasurableSet.of_discrete (s := {i | (if i < n then some (c i).1 else none) = ω}))

omit [Fintype κ] in
theorem meas_E (ω : Option κ) : Measurable fun t => (mkRow s b ν θ n c a f).E t ω :=
  (measurable_from_top (f := fun i => (if i < n then DD s b ν (some (c i).1) ((c i).2.2 - 1) else fun _ => 0) ω)).comp
    (measurable_ix (s := s) (n := n) (c := c) (a := a))

omit [Fintype κ] in
theorem meas_G (ω : Option κ) : Measurable fun t => (mkRow s b ν θ n c a f).G t ω :=
  (measurable_from_top (f := fun i => (if i < n then GG s ν θ (some (c i).1) (c i).2.2 else fun _ => 0) ω)).comp
    (measurable_ix (s := s) (n := n) (c := c) (a := a))

omit [Fintype κ] in
theorem meas_H (ω : Option κ) : Measurable fun t => (mkRow s b ν θ n c a f).H t ω :=
  (measurable_from_top (f := fun i => (if i < n then HH s ν θ a (c i).2.1 else f) ω)).comp
    (measurable_ix (s := s) (n := n) (c := c) (a := a))

include P

theorem E_nonneg (t : ℝ) (ω : Option κ) : 0 ≤ (mkRow s b ν θ n c a f).E t ω := by
  change 0 ≤ (if ix s n c a t < n then DD s b ν (some (c (ix s n c a t)).1) ((c (ix s n c a t)).2.2 - 1)
    else fun _ => 0) ω
  split_ifs
  · exact P.DD_nonneg _ _ _
  · exact le_rfl

omit [Fintype κ] P in
theorem G_nonneg (t : ℝ) (ω : Option κ) : 0 ≤ (mkRow s b ν θ n c a f).G t ω := by
  change 0 ≤ (if ix s n c a t < n then GG s ν θ (some (c (ix s n c a t)).1) (c (ix s n c a t)).2.2
    else fun _ => 0) ω
  split_ifs
  · exact GG_nonneg _ _ _
  · exact le_rfl

theorem G_le_one (t : ℝ) (ω : Option κ) : (mkRow s b ν θ n c a f).G t ω ≤ 1 := by
  change (if ix s n c a t < n then GG s ν θ (some (c (ix s n c a t)).1) (c (ix s n c a t)).2.2
    else fun _ => 0) ω ≤ 1
  split_ifs
  · exact P.GG_le_one _ _ _
  · exact zero_le_one

omit [Fintype κ] P in
theorem H_nonneg (hf0 : ∀ ω, 0 ≤ f ω) (t : ℝ) (ω : Option κ) : 0 ≤ (mkRow s b ν θ n c a f).H t ω := by
  change 0 ≤ (if ix s n c a t < n then HH s ν θ a (c (ix s n c a t)).2.1 else f) ω
  split_ifs
  · exact HH_nonneg _ _ _
  · exact hf0 ω

omit [Fintype κ] P in
theorem H_none (hf1 : f none = 1) (t : ℝ) : (mkRow s b ν θ n c a f).H t none = 1 := by
  change (if ix s n c a t < n then HH s ν θ a (c (ix s n c a t)).2.1 else f) none = 1
  split_ifs
  · rfl
  · exact hf1

section level

variable [DecidableEq κ]

omit [Fintype κ] P in
theorem cont_D (ω : Option κ) : Continuous fun t => (mkRow s b ν θ n c a f).D (wt s b) t ω :=
  (intervalIntegral.continuous_primitive (fun u t => intervalIntegrable_idx (ℓ := fun i => len s a (c i)) (n := n)
    (fun i => if (if i < n then some (c i).1 else none) = ω then (1 : ℝ) else 0) u t) 0).div_const _

omit P in
theorem meas_A : Measurable ((mkRow s b ν θ n c a f).A (wt s b)) :=
  Finset.measurable_sum _ fun ω _ => ((cont_D ω).measurable.mul (meas_G ω)).const_mul _

omit P [DecidableEq κ] in
theorem meas_C : Measurable ((mkRow s b ν θ n c a f).C (wt s b)) :=
  Finset.measurable_sum _ fun ω _ => ((meas_E ω).mul (meas_H ω)).const_mul _

variable (e : IsEnum s ν a i₀ n c)

include e

theorem D_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) (ω : Option κ) :
    0 ≤ (mkRow s b ν θ n c a f).D (wt s b) t ω :=
  (P.DD_nonneg _ _ _).trans (P.le_D e ht ω)

theorem A_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) :
    0 ≤ (mkRow s b ν θ n c a f).A (wt s b) t :=
  sum_nonneg fun ω _ => mul_nonneg (P.wt_pos ω).le (mul_nonneg (P.D_nonneg e ht ω) (G_nonneg _ _))

theorem A_le {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) :
    (mkRow s b ν θ n c a f).A (wt s b) t ≤ t := by
  nth_rw 2 [← P.mean_D ht]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (P.D_nonneg e ht ω) (P.G_le_one _ _)) (P.wt_pos ω).le

omit e [DecidableEq κ] in
theorem C_nonneg (hf0 : ∀ ω, 0 ≤ f ω) (t : ℝ) : 0 ≤ (mkRow s b ν θ n c a f).C (wt s b) t :=
  sum_nonneg fun ω _ => mul_nonneg (P.wt_pos ω).le (mul_nonneg (P.E_nonneg _ _) (H_nonneg hf0 _ _))

theorem integrable_rho (hf0 : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) :
    IntegrableOn ((mkRow s b ν θ n c a f).rho hb (wt s b)) (Set.Ioc 0 t) := by
  have hcont : ContinuousOn hb (Set.Ioc 0 t) := by
    have : LipschitzOnWith 1 hb (Set.Ioc 0 t) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      simpa [Real.dist_eq] using P.hblip x y hx.1.le hy.1.le
    exact this.continuousOn
  have hm : AEMeasurable ((mkRow s b ν θ n c a f).rho hb (wt s b)) (volume.restrict (Set.Ioc 0 t)) :=
    AEMeasurable.max ((measurable_const.sub meas_A).sub meas_C).aemeasurable
      (hcont.aemeasurable measurableSet_Ioc)
  refine Integrable.of_bound (C := 1 + hb 0 + t) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu => ?_)
  have hu' : u ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x := ⟨hu.1.le, hu.2.trans ht.2⟩
  rw [Real.norm_of_nonneg (P.rho_nonneg hu.1.le)]
  have h1 := P.A_nonneg e hu'
  have h2 := P.C_nonneg (n := n) (c := c) (a := a) hf0 u
  have h3 := P.hblip u 0 hu.1.le le_rfl
  have h4 := P.hb0 0 le_rfl
  rw [sub_zero, abs_of_pos hu.1] at h3
  have h5 := le_abs_self (hb u - hb 0)
  exact max_le (by linarith [ht.1]) (by linarith [hu.2])

/-- The mean of (R2): `(1 - t) ^ 2` is a bound for the open pairs, and it is at least `ζ ^ 2`. -/
theorem sq_le (hi₀ : i₀ ≤ s.N) (ha : s.ehat a ≤ ν ^ 2) (hf0 : ∀ ω, 0 ≤ f ω) (hf : ∀ ω, f ω ≤ HH s ν θ a i₀ ω)
    (hf1 : f none = 1) {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) : ζ ^ 2 ≤ (1 - t) ^ 2 := by
  set r := mkRow s b ν θ n c a f with hr
  have hrho : IntervalIntegrable (r.rho hb (wt s b)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (P.integrable_rho e hf0 ht)
  have hEH : ∀ ω, IntervalIntegrable (fun u => 2 * r.E u ω * r.H u ω) volume 0 t := fun ω =>
    intervalIntegrable_idx (ℓ := fun i => len s a (c i)) (n := n)
      (fun i => 2 * (if i < n then DD s b ν (some (c i).1) ((c i).2.2 - 1) else fun _ => 0) ω *
        (if i < n then HH s ν θ a (c i).2.1 else f) ω) 0 t
  have h1 : ζ ^ 2 ≤ ∑ ω, wt s b ω * r.H t ω := by
    rw [P.hζ, Fintype.sum_option, H_none hf1, mul_one]
    exact le_add_of_nonneg_right (sum_nonneg fun K _ => mul_nonneg (P.wt_pos _).le (H_nonneg hf0 _ _))
  have h2 : ∑ ω, wt s b ω * r.H t ω ≤
      ∑ ω, wt s b ω * (1 - r.free hb (wt s b) t ω - r.hits t ω) :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (P.r2_hb e hi₀ ha hf ht ω) (P.wt_pos ω).le
  have h3 : ∑ ω, wt s b ω * r.free hb (wt s b) t ω = ∫ u in (0 : ℝ)..t, 2 * r.rho hb (wt s b) u := by
    have h4 : ∀ ω ∈ univ, wt s b ω * r.free hb (wt s b) t ω =
        ∫ u in (0 : ℝ)..t, if r.k u = ω then 2 * r.rho hb (wt s b) u else 0 := fun ω _ => by
      rw [Row.free, mul_div_cancel₀ _ (P.wt_pos ω).ne']
    rw [sum_congr rfl h4, ← intervalIntegral.integral_finsetSum]
    · simp
    · intro ω _
      have h5 := (hrho.const_mul 2)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at h5 ⊢
      refine (h5.indicator (meas_k (s := s) (b := b) (ν := ν) (θ := θ) (n := n) (c := c) (a := a) (f := f) ω)).congr ?_
      refine Filter.Eventually.of_forall fun u => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hr]
  have h4 : ∑ ω, wt s b ω * r.hits t ω = ∫ u in (0 : ℝ)..t, 2 * r.C (wt s b) u := by
    have h5 : ∀ u, 2 * r.C (wt s b) u = ∑ ω, wt s b ω * (2 * r.E u ω * r.H u ω) := fun u => by
      rw [Row.C, ip, mul_sum]
      exact sum_congr rfl fun ω _ => by ring
    simp only [h5]
    rw [intervalIntegral.integral_finsetSum fun ω _ => (hEH ω).const_mul _]
    exact sum_congr rfl fun ω _ => by rw [intervalIntegral.integral_const_mul, Row.hits]
  have hC : IntervalIntegrable (fun u => 2 * r.C (wt s b) u) volume 0 t := by
    have h5 : (fun u => 2 * r.C (wt s b) u) = fun u => ∑ ω, wt s b ω * (2 * r.E u ω * r.H u ω) := by
      funext u
      rw [Row.C, ip, mul_sum]
      exact sum_congr rfl fun ω _ => by ring
    rw [h5]
    have := IntervalIntegrable.sum univ fun ω _ => (hEH ω).const_mul (wt s b ω)
    convert this using 1
    funext u; simp
  have h5 : ∫ u in (0 : ℝ)..t, 2 * (1 - u) ≤ ∫ u in (0 : ℝ)..t, (2 * r.rho hb (wt s b) u + 2 * r.C (wt s b) u) := by
    refine intervalIntegral.integral_mono_on ht.1 ?_ ((hrho.const_mul 2).add hC) fun u hu => ?_
    · exact (by fun_prop : Continuous fun u : ℝ => 2 * (1 - u)).intervalIntegrable _ _
    · have h6 := P.A_le (f := f) e ⟨hu.1, hu.2.trans ht.2⟩
      have h7 : 1 - r.A (wt s b) u - r.C (wt s b) u ≤ r.rho hb (wt s b) u := le_max_left _ _
      linarith
  rw [intervalIntegral.integral_add (hrho.const_mul 2) hC, ← h3, ← h4] at h5
  have h6 : ∫ u in (0 : ℝ)..t, 2 * (1 - u) = 2 * t - t ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp), integral_id]
    simp
    ring
  simp only [mul_sub, mul_one, sum_sub_distrib, P.sum_wt] at h2
  rw [h6] at h5
  nlinarith

theorem level_bound (hi₀ : i₀ ≤ s.N) (ha : s.ehat a ≤ ν ^ 2) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : ∀ ω, f ω ≤ HH s ν θ a i₀ ω) (hf1 : f none = 1) : (mkRow s b ν θ n c a f).x ≤ 1 - ζ := by
  have hζ : 0 < ζ := by
    have h1 : 0 < ζ ^ 2 := by rw [P.hζ]; exact P.wt_pos none
    exact lt_of_le_of_ne P.hζ0 fun h0 => by rw [← h0] at h1; simp at h1
  have hζ1 : ζ ≤ 1 := by
    have h1 : ζ ^ 2 ≤ 1 := by
      rw [P.hζ]; have := P.b_pos; have : 0 < 2 / b := by positivity
      linarith
    nlinarith
  by_contra hc
  push Not at hc
  have h1 : 1 - ζ < min (mkRow s b ν θ n c a f).x 1 := lt_min hc (by linarith)
  have h2 := min_le_right (mkRow s b ν θ n c a f).x 1
  have h3 := P.sq_le e hi₀ ha hf0 hf hf1 (t := min (mkRow s b ν θ n c a f).x 1)
    ⟨by linarith, min_le_left _ _⟩
  nlinarith

/-- (R1) and (R2) for the row of a good `a`. -/
theorem valid (hi₀ : i₀ ≤ s.N) (ha : s.ehat a ≤ ν ^ 2) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : ∀ ω, f ω ≤ HH s ν θ a i₀ ω) (hf1 : f none = 1) : (mkRow s b ν θ n c a f).Valid h (wt s b) where
  x_nonneg := P.x_nonneg
  x_le_one := (P.level_bound e hi₀ ha hf0 hf hf1).trans (by linarith [P.hζ0])
  meas_k := meas_k
  meas_E := meas_E
  meas_G := meas_G
  meas_H := meas_H
  E_nonneg := P.E_nonneg
  E_bdd := by
    refine ⟨b / 2 * C₀, fun t ω => ?_⟩
    change (if ix s n c a t < n then DD s b ν (some (c (ix s n c a t)).1) ((c (ix s n c a t)).2.2 - 1)
      else fun _ => 0) ω ≤ _
    split_ifs with h1
    · have := (mem_Icc.1 (mem_blocks.1 (e.mem _ h1)).2.1).2
      exact P.DD_le _ (by omega) _
    · exact mul_nonneg (by linarith [P.b_pos]) P.hC.le
  G_nonneg := G_nonneg
  G_le_one := P.G_le_one
  H_nonneg := H_nonneg hf0
  H_le_one := fun t ω => (H_le_HH hf t ω).trans (P.HH_le_one _ _ _)
  H_anti := by
    intro ω u _ t _ hut
    have hle : ix s n c a u ≤ ix s n c a t := idx_mono hut
    change (if ix s n c a t < n then HH s ν θ a (c (ix s n c a t)).2.1 else f) ω ≤
      (if ix s n c a u < n then HH s ν θ a (c (ix s n c a u)).2.1 else f) ω
    split_ifs with h1 h2 h2
    · exact P.HH_anti a ω (e.mono _ _ hle h1)
    · omega
    · exact (hf ω).trans (P.HH_anti a ω (mem_Icc.1 (mem_blocks.1 (e.mem _ h2)).1).2)
    · exact le_rfl
  r2 := by
    intro t ht ω
    have h1 := P.r2_hb e hi₀ ha hf ht ω
    have h2 := P.level_bound e hi₀ ha hf0 hf hf1
    have h3 : (mkRow s b ν θ n c a f).free h (wt s b) t ω = (mkRow s b ν θ n c a f).free hb (wt s b) t ω := by
      unfold Row.free
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ht.1] at hu
      simp only [Row.rho, P.hbh u hu.1 (by linarith [hu.2, ht.2])]
    rw [h3]
    exact h1

end level

end TriangleGame.Rep.Hyp
