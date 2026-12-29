module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Two tools for the sum: bounded measurable functions, and an inequality of Gronwall type
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace TriangleGame.Row.SumUp

/-- A measurable function that is bounded on `[a, b]` is integrable there. -/
theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b) (hf : Measurable f)
    (h : ∀ t ∈ Icc a b, |f t| ≤ B) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := B) (by simp) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact h t (Ioc_subset_Icc_self ht)

/-- If `c^t = ∫_0^t e H` with `0 ≤ H_s ≤ 1 - c^s`, then `1 - c^x ≥ exp (- ∫_0^x e)`.
The text uses this in Step 3 of Appendix `A:dual`, as `U ≤ u` and `V ≤ v`. -/
theorem exp_neg_le_one_sub {e H : ℝ → ℝ} {x B : ℝ} (hx : 0 ≤ x) (he : Measurable e)
    (hH : Measurable H) (he0 : ∀ t, 0 ≤ e t) (heB : ∀ t, e t ≤ B) (hH0 : ∀ t ∈ Icc 0 x, 0 ≤ H t)
    (hHc : ∀ t ∈ Icc 0 x, H t ≤ 1 - ∫ s in (0 : ℝ)..t, e s * H s) :
    Real.exp (-∫ s in (0 : ℝ)..x, e s) ≤ 1 - ∫ s in (0 : ℝ)..x, e s * H s := by
  have hB : 0 ≤ B := (he0 0).trans (heB 0)
  have ie : ∀ a b : ℝ, IntervalIntegrable e volume a b := fun a b => by
    rcases le_total a b with h | h
    · exact intervalIntegrable_of_bdd (B := B) h he fun t _ => by
        rw [abs_of_nonneg (he0 t)]; exact heB t
    · exact (intervalIntegrable_of_bdd (B := B) h he fun t _ => by
        rw [abs_of_nonneg (he0 t)]; exact heB t).symm
  -- replace `H` by a bounded function
  set H' : ℝ → ℝ := (Icc 0 x).indicator H with hH'
  have hH'm : Measurable H' := hH.indicator measurableSet_Icc
  have hcongr : ∀ t ∈ Icc 0 x, ∫ s in (0 : ℝ)..t, e s * H s = ∫ s in (0 : ℝ)..t, e s * H' s := by
    intro t ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp [hH', indicator_of_mem (show s ∈ Icc 0 x from ⟨hs.1, hs.2.trans ht.2⟩)]
  have hH'0 : ∀ t, 0 ≤ H' t := fun t => indicator_nonneg hH0 t
  have hcnn : ∀ t ∈ Icc 0 x, 0 ≤ ∫ s in (0 : ℝ)..t, e s * H' s := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun s _ => mul_nonneg (he0 s) (hH'0 s)
  have hH'c : ∀ t ∈ Icc 0 x, H' t ≤ 1 - ∫ s in (0 : ℝ)..t, e s * H' s := by
    intro t ht
    rw [← hcongr t ht, hH', indicator_of_mem ht]
    exact hHc t ht
  have hH'1 : ∀ t, H' t ≤ 1 := by
    intro t
    by_cases ht : t ∈ Icc 0 x
    · linarith [hH'c t ht, hcnn t ht]
    · simp [hH', indicator_of_notMem ht]
  have ic : ∀ a b : ℝ, IntervalIntegrable (fun s => e s * H' s) volume a b := by
    have key : ∀ t, |e t * H' t| ≤ B := fun t => by
      rw [abs_of_nonneg (mul_nonneg (he0 t) (hH'0 t))]
      calc e t * H' t ≤ e t * 1 := mul_le_mul_of_nonneg_left (hH'1 t) (he0 t)
        _ ≤ B := by simpa using heB t
    intro a b
    rcases le_total a b with h | h
    · exact intervalIntegrable_of_bdd (B := B) h (he.mul hH'm) fun t _ => key t
    · exact (intervalIntegrable_of_bdd (B := B) h (he.mul hH'm) fun t _ => key t).symm
  rw [hcongr x ⟨hx, le_rfl⟩]
  set c : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, e s * H' s with hc
  set W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, e s with hW
  have cc : Continuous c := intervalIntegral.continuous_primitive ic 0
  have cW : Continuous W := intervalIntegral.continuous_primitive ie 0
  have cmono : ∀ {s t : ℝ}, s ≤ t → c s ≤ c t := fun {s t} hst => by
    have := intervalIntegral.integral_interval_sub_left (ic 0 t) (ic 0 s)
    have h2 : 0 ≤ ∫ τ in s..t, e τ * H' τ :=
      intervalIntegral.integral_nonneg hst fun τ _ => mul_nonneg (he0 τ) (hH'0 τ)
    simp only [hc]; linarith
  have main : ∀ ⦃t⦄, t ∈ Icc 0 x → -((1 - c t) * Real.exp (W t)) ≤ -1 := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B' := fun _ => 0) ?_ ?_
      continuousOn_const (fun t _ => hasDerivWithinAt_const t _ _) ?_
    · exact (((continuous_const.sub cc).mul (Real.continuous_exp.comp cW)).neg).continuousOn
    · simp [hc, hW]
    · intro t ht r hr
      set G := (1 - c t) * Real.exp (W t) with hG
      have h1c : 0 ≤ 1 - c t := (hH'0 t).trans (hH'c t ⟨ht.1, ht.2.le⟩)
      have hG0 : 0 ≤ G := mul_nonneg h1c (Real.exp_pos _).le
      apply Eventually.frequently
      have e1 : ∀ᶠ z in 𝓝[>] t, z ≤ x :=
        mem_of_superset (Ioc_mem_nhdsGT ht.2) fun z hz => hz.2
      have tend1 : Tendsto (fun z => B * (z - t)) (𝓝[>] t) (𝓝 0) := by
        have : Continuous fun z => B * (z - t) := by fun_prop
        simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
      have tend2 : Tendsto (fun z => G * B ^ 2 * (z - t)) (𝓝[>] t) (𝓝 0) := by
        have : Continuous fun z => G * B ^ 2 * (z - t) := by fun_prop
        simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
      filter_upwards [e1, tend1.eventually (gt_mem_nhds one_pos), tend2.eventually (gt_mem_nhds hr),
        self_mem_nhdsWithin] with z hzx hz1 hz2 hzt
      have hzt : t < z := hzt
      have hpos : 0 < z - t := sub_pos.2 hzt
      set δ := W z - W t with hδ
      have hδ' : δ = ∫ s in t..z, e s := by
        rw [hδ]; exact intervalIntegral.integral_interval_sub_left (ie 0 z) (ie 0 t)
      have hδ0 : 0 ≤ δ := by
        rw [hδ']; exact intervalIntegral.integral_nonneg hzt.le fun s _ => he0 s
      have hδB : δ ≤ B * (z - t) := by
        rw [hδ']
        have := intervalIntegral.integral_mono_on hzt.le (ie t z)
          (intervalIntegrable_const (c := B)) fun s _ => heB s
        simpa [mul_comm] using this
      have hcz : c z - c t ≤ (1 - c t) * δ := by
        have h1 : c z - c t = ∫ s in t..z, e s * H' s :=
          intervalIntegral.integral_interval_sub_left (ic 0 z) (ic 0 t)
        rw [h1, hδ', ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hzt.le (ic t z) ((ie t z).const_mul _) ?_
        intro s hs
        have h2 := hH'c s ⟨ht.1.trans hs.1, hs.2.trans hzx⟩
        have h3 := cmono hs.1
        have h4 : H' s ≤ 1 - c t := by simp only [hc] at h3 ⊢; linarith
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right h4 (he0 s)
      have hexp : Real.exp (W z) = Real.exp (W t) * Real.exp δ := by
        rw [← Real.exp_add]; congr 1; ring
      have h5 : (1 - δ) * (1 + δ) ≤ (1 - δ) * Real.exp δ :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp δ]) (by linarith)
      have h6 : G * (1 - δ ^ 2) ≤ (1 - c z) * Real.exp (W z) := by
        calc G * (1 - δ ^ 2) ≤ G * ((1 - δ) * Real.exp δ) :=
              mul_le_mul_of_nonneg_left (by linarith) hG0
          _ = ((1 - c t) * (1 - δ)) * Real.exp (W z) := by rw [hexp, hG]; ring
          _ ≤ (1 - c z) * Real.exp (W z) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have h7 : G * δ ^ 2 ≤ G * (B * (z - t)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδB 2) hG0
      rw [slope_def_field, div_lt_iff₀ hpos]
      have h8 := mul_lt_mul_of_pos_right hz2 hpos
      nlinarith [h6, h7, h8]
  have h := main ⟨hx, le_rfl⟩
  have h9 : 1 ≤ (1 - c x) * Real.exp (W x) := by linarith
  calc Real.exp (-W x) = 1 * Real.exp (-W x) := (one_mul _).symm
    _ ≤ ((1 - c x) * Real.exp (W x)) * Real.exp (-W x) :=
        mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le
    _ = 1 - c x := by rw [mul_assoc, ← Real.exp_add]; simp

end TriangleGame.Row.SumUp
