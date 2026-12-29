module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculus with finitely many exceptional times

* `mono_of_deriv`: a continuous function whose derivative is `≥ 0` outside a finite set is monotone.
* `exists_acc`: an integrand that is bounded, and continuous outside a finite set, has a continuous
  primitive that starts at `0`.
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set

theorem mono_of_deriv {F : ℝ → ℝ} {B : Set ℝ} (hB : B.Finite) {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ B → ∃ d, HasDerivAt F d t ∧ 0 ≤ d) : F a ≤ F b := by
  induction B, hB using Set.Finite.induction_on generalizing a b with
  | empty =>
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hF ?_ ?_ (left_mem_Icc.2 hab)
      (right_mem_Icc.2 hab) hab
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, h, -⟩ := hd t ht (by simp)
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, h, h0⟩ := hd t ht (by simp)
      rw [h.deriv]; exact h0
  | @insert c B _ _ ih =>
    by_cases hc : c ∈ Ioo a b
    · have h1 : F a ≤ F c := ih hc.1.le (hF.mono (Icc_subset_Icc_right hc.2.le)) fun t ht htB ↦
        hd t ⟨ht.1, ht.2.trans hc.2⟩ (by simp [htB, ht.2.ne])
      have h2 : F c ≤ F b := ih hc.2.le (hF.mono (Icc_subset_Icc_left hc.1.le)) fun t ht htB ↦
        hd t ⟨hc.1.trans ht.1, ht.2⟩ (by simp [htB, ht.1.ne'])
      exact h1.trans h2
    · exact ih hab hF fun t ht htB ↦ hd t ht (by
        rintro (rfl | h)
        exacts [hc ht, htB h])

/-- Primitive of a function that is bounded and continuous outside a finite set. -/
theorem exists_acc {φ : ℝ → ℝ} {B : Set ℝ} (hB : B.Finite) {T C : ℝ} (hT : 0 ≤ T)
    (hc : ∀ t ∈ Ioo 0 T, t ∉ B → ContinuousAt φ t) (hb : ∀ t ∈ Icc 0 T, |φ t| ≤ C) :
    ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ ContinuousOn Φ (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, t ∉ B → HasDerivAt Φ (φ t) t := by
  have hmeas : MeasureTheory.AEStronglyMeasurable φ (MeasureTheory.volume.restrict (Ioc 0 T)) := by
    have h1 : MeasureTheory.AEStronglyMeasurable φ
        (MeasureTheory.volume.restrict (Ioo 0 T \ B)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ (hc t ht.1 ht.2).continuousWithinAt) ?_
      exact measurableSet_Ioo.diff hB.measurableSet
    have h2 : (Ioo 0 T \ B : Set ℝ) =ᵐ[MeasureTheory.volume] Ioc 0 T := by
      have h3 : (Ioo 0 T \ B : Set ℝ) =ᵐ[MeasureTheory.volume] Ioo 0 T :=
        MeasureTheory.sdiff_null_ae_eq_self (hB.measure_zero _)
      exact h3.trans MeasureTheory.Ioo_ae_eq_Ioc
    rwa [MeasureTheory.Measure.restrict_congr_set h2] at h1
  have hint : IntervalIntegrable φ MeasureTheory.volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine MeasureTheory.Integrable.of_bound hmeas C
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ ?_))
    exact hb t ⟨ht.1.le, ht.2⟩
  refine ⟨fun t ↦ ∫ s in (0:ℝ)..t, φ s, by simp, ?_, ?_⟩
  · have := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      (f := φ) (a := 0) (b := T) (by
        rw [uIcc_of_le hT]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hint)
    rwa [uIcc_of_le hT] at this
  · intro t ht htB
    have h1 : IntervalIntegrable φ MeasureTheory.volume 0 t :=
      hint.mono_set (by rw [uIcc_of_le hT, uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)
    refine intervalIntegral.integral_hasDerivAt_right h1 ?_ (hc t ht htB)
    refine ⟨Ioc 0 T, Ioc_mem_nhds ht.1 ht.2, hmeas⟩

end TriangleGame.GroupModel
