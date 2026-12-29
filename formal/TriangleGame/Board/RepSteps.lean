module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Step functions with finitely many blocks

`n` blocks with the lengths `ℓ 0, …, ℓ (n - 1)` are put next to each other, starting at the level `0`. `idx t` is
the number of the block that contains the level `t`; it is `n` for the levels after the last block.
-/

@[expose] public section

open Finset MeasureTheory

namespace TriangleGame.Steps

variable (ℓ : ℕ → ℝ) (n : ℕ)

/-- The first level of the block `i`. -/
def start (i : ℕ) : ℝ := ∑ i' ∈ range i, ℓ i'

/-- The number of the block that contains the level `t`. -/
noncomputable def idx (t : ℝ) : ℕ := #{i ∈ range n | start ℓ (i + 1) ≤ t}

/-- The length of the part of the block `i` below the level `t`. -/
noncomputable def part (i : ℕ) (t : ℝ) : ℝ := max (min t (start ℓ (i + 1)) - start ℓ i) 0

variable {ℓ n}

theorem start_zero : start ℓ 0 = 0 := by simp [start]

theorem start_succ (i : ℕ) : start ℓ (i + 1) = start ℓ i + ℓ i := by simp [start, sum_range_succ]

theorem start_mono (hℓ : ∀ i, 0 ≤ ℓ i) : Monotone (start ℓ) :=
  monotone_nat_of_le_succ fun i => by rw [start_succ]; linarith [hℓ i]

theorem start_nonneg (hℓ : ∀ i, 0 ≤ ℓ i) (i : ℕ) : 0 ≤ start ℓ i := by
  rw [← start_zero (ℓ := ℓ)]; exact start_mono hℓ (Nat.zero_le i)

theorem idx_le (t : ℝ) : idx ℓ n t ≤ n := by
  simpa [idx] using card_filter_le (range n) fun i => start ℓ (i + 1) ≤ t

theorem lt_idx (hℓ : ∀ i, 0 ≤ ℓ i) {i : ℕ} {t : ℝ} : i < idx ℓ n t ↔ i < n ∧ start ℓ (i + 1) ≤ t := by
  constructor
  · intro h
    by_contra hc
    have : {i ∈ range n | start ℓ (i + 1) ≤ t} ⊆ range i := by
      intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      by_contra hij
      push Not at hij
      exact hc ⟨by omega, (start_mono hℓ (by omega)).trans hj.2⟩
    have := card_le_card this
    rw [card_range] at this
    unfold idx at h
    omega
  · rintro ⟨h1, h2⟩
    have : range (i + 1) ⊆ {i ∈ range n | start ℓ (i + 1) ≤ t} := by
      intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      exact ⟨by omega, (start_mono hℓ (by omega)).trans h2⟩
    have := card_le_card this
    rw [card_range] at this
    unfold idx
    omega

theorem idx_mono : Monotone (idx ℓ n) := fun s t hst =>
  card_le_card fun i hi => by
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans hst⟩

theorem measurable_idx : Measurable (idx ℓ n) := idx_mono.measurable

theorem lt_start (hℓ : ∀ i, 0 ≤ ℓ i) {t : ℝ} (h : idx ℓ n t < n) : t < start ℓ (idx ℓ n t + 1) := by
  by_contra hc
  exact lt_irrefl _ ((lt_idx hℓ).2 ⟨h, not_lt.1 hc⟩)

theorem start_le (hℓ : ∀ i, 0 ≤ ℓ i) {t : ℝ} (ht : 0 ≤ t) : start ℓ (idx ℓ n t) ≤ t := by
  rcases h : idx ℓ n t with _ | i
  · rwa [start_zero]
  · exact ((lt_idx hℓ).1 (by omega : i < idx ℓ n t)).2

theorem idx_eq (hℓ : ∀ i, 0 ≤ ℓ i) {i : ℕ} {t : ℝ} (hi : i < n) (h1 : start ℓ i ≤ t) (h2 : t < start ℓ (i + 1)) :
    idx ℓ n t = i := by
  apply le_antisymm
  · by_contra hc
    exact absurd ((lt_idx hℓ).1 (not_le.1 hc)).2 (not_le.2 h2)
  · rcases i with _ | j
    · exact Nat.zero_le _
    · exact (lt_idx hℓ).2 ⟨by omega, h1⟩

theorem idx_end (hℓ : ∀ i, 0 ≤ ℓ i) {t : ℝ} (h : start ℓ n ≤ t) : idx ℓ n t = n := by
  apply le_antisymm (idx_le t)
  rcases n with _ | m
  · exact Nat.zero_le _
  · exact (lt_idx hℓ).2 ⟨by omega, h⟩

theorem idx_lt (hℓ : ∀ i, 0 ≤ ℓ i) {t : ℝ} (ht : 0 ≤ t) (h : t < start ℓ n) : idx ℓ n t < n := by
  apply lt_of_le_of_ne (idx_le t)
  intro hc
  have := start_le (n := n) hℓ ht
  rw [hc] at this
  linarith

theorem part_nonneg (i : ℕ) (t : ℝ) : 0 ≤ part ℓ i t := le_max_right _ _

theorem part_le (hℓ : ∀ i, 0 ≤ ℓ i) (i : ℕ) (t : ℝ) : part ℓ i t ≤ ℓ i :=
  max_le (by have := min_le_right t (start ℓ (i + 1)); rw [start_succ] at this ⊢; linarith) (hℓ i)

theorem part_full (hℓ : ∀ i, 0 ≤ ℓ i) {i : ℕ} {t : ℝ} (h : i < idx ℓ n t) : part ℓ i t = ℓ i := by
  rw [part, min_eq_right ((lt_idx hℓ).1 h).2, start_succ, add_sub_cancel_left, max_eq_left (hℓ i)]

theorem part_zero (hℓ : ∀ i, 0 ≤ ℓ i) {i : ℕ} {t : ℝ} (hi : i < n) (h : idx ℓ n t < i) : part ℓ i t = 0 := by
  apply max_eq_right
  have h1 := lt_start hℓ (h.trans hi)
  have h2 := start_mono hℓ (Nat.succ_le_of_lt h)
  have := min_le_left t (start ℓ (i + 1))
  simp only [Nat.succ_eq_add_one] at h2
  linarith

/-- The integral of a step function: the sum over the blocks. -/
theorem integral_idx (hℓ : ∀ i, 0 ≤ ℓ i) (φ : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ start ℓ n) :
    ∫ s in (0 : ℝ)..t, φ (idx ℓ n s) = ∑ i ∈ range n, φ i * part ℓ i t := by
  rw [intervalIntegral.integral_of_le ht, ← integral_Ico_eq_integral_Ioc]
  have h1 : ∀ s ∈ Set.Ico 0 t, φ (idx ℓ n s) =
      ∑ i ∈ range n, φ i * (Set.Ico (start ℓ i) (start ℓ (i + 1))).indicator (fun _ => (1 : ℝ)) s := by
    intro s hs
    have hlt := idx_lt hℓ hs.1 (hs.2.trans_le htn)
    rw [sum_eq_single (idx ℓ n s)]
    · rw [Set.indicator_of_mem (show s ∈ Set.Ico _ _ from ⟨start_le hℓ hs.1, lt_start hℓ hlt⟩), mul_one]
    · intro i hi hne
      rw [Set.indicator_of_notMem, mul_zero]
      exact fun hc => hne (idx_eq hℓ (mem_range.1 hi) hc.1 hc.2).symm
    · exact fun hc => absurd (mem_range.2 hlt) hc
  rw [setIntegral_congr_fun measurableSet_Ico h1, integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ico]
    congr 1
    rw [setIntegral_const, Set.Ico_inter_Ico, smul_eq_mul, mul_one, Real.volume_real_Ico, part,
      sup_eq_right.2 (start_nonneg hℓ i)]
  · intro i _
    apply Integrable.const_mul
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ico

theorem integrableOn_idx (φ : ℕ → ℝ) (u t : ℝ) : IntegrableOn (fun s => φ (idx ℓ n s)) (Set.Ioc u t) := by
  refine Measure.integrableOn_of_bounded (M := ∑ i ∈ range (n + 1), |φ i|) (by simp)
    ((measurable_from_top (f := φ)).comp measurable_idx).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun s => ?_
  exact single_le_sum (f := fun i => |φ i|) (fun _ _ => abs_nonneg _) (mem_range.2 (Nat.lt_succ_of_le (idx_le s)))

theorem intervalIntegrable_idx (φ : ℕ → ℝ) (u t : ℝ) :
    IntervalIntegrable (fun s => φ (idx ℓ n s)) volume u t :=
  ⟨integrableOn_idx φ u t, integrableOn_idx φ t u⟩

/-- A nonnegative function below a step function. It need not be measurable. -/
theorem integral_le_idx (hℓ : ∀ i, 0 ≤ ℓ i) {ψ : ℝ → ℝ} (φ : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ start ℓ n)
    (h0 : ∀ s ∈ Set.Ico 0 t, 0 ≤ ψ s) (h : ∀ s ∈ Set.Ico 0 t, ψ s ≤ φ (idx ℓ n s)) :
    ∫ s in (0 : ℝ)..t, ψ s ≤ ∑ i ∈ range n, φ i * part ℓ i t := by
  rw [← integral_idx hℓ φ ht htn, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  refine integral_mono_of_nonneg ?_ ((integrableOn_idx φ 0 t).congr_set_ae Ico_ae_eq_Ioc) ?_
  · exact (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall h0)
  · exact (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall h)

/-- A finite set can be listed in the order of a given function `g`. -/
theorem exists_enum {T : Type*} [Nonempty T] (S : Finset T) (g : T → ℕ) :
    ∃ (n : ℕ) (c : ℕ → T), (∀ i < n, c i ∈ S) ∧ (∀ i j, i ≤ j → j < n → g (c i) ≤ g (c j)) ∧
      ∀ F : T → ℝ, ∑ i ∈ range n, F (c i) = ∑ x ∈ S, F x := by
  classical
  let u : Fin #S → S := S.equivFin.symm
  let σ := Tuple.sort fun i => g (u i)
  have hσ : Monotone ((fun i => g (u i)) ∘ σ) := Tuple.monotone_sort _
  refine ⟨#S, fun i => if h : i < #S then (u (σ ⟨i, h⟩) : T) else Classical.arbitrary T, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_eq_left]
    exact (u _).2
  · intro i j hij hj
    simp only [hj, hij.trans_lt hj, dite_eq_left]
    exact hσ (show (⟨i, _⟩ : Fin #S) ≤ ⟨j, hj⟩ from hij)
  · intro F
    rw [← Fin.sum_univ_eq_sum_range (fun i => F (if h : i < #S then (u (σ ⟨i, h⟩) : T) else Classical.arbitrary T))]
    simp only [Fin.is_lt, dite_eq_left, Fin.eta]
    rw [Equiv.sum_comp σ fun i => F (u i), Equiv.sum_comp S.equivFin.symm fun x : S => F x, sum_coe_sort]

section cells

variable {T : Type*} {S : Finset T} {g : T → ℕ} {c : ℕ → T} {L : T → ℝ}

/-- The value of `g` for the block at the level `t`, and `i₀` at the end. -/
noncomputable def cell (g : T → ℕ) (c : ℕ → T) (ℓ : ℕ → ℝ) (n i₀ : ℕ) (t : ℝ) : ℕ :=
  if idx ℓ n t < n then g (c (idx ℓ n t)) else i₀

/-- The blocks up to the level `t` are in cells up to the present one. -/
theorem sum_part_le (hL : ∀ x, 0 ≤ L x) (hg : ∀ i j, i ≤ j → j < n → g (c i) ≤ g (c j))
    (hF : ∀ F : T → ℝ, ∑ i ∈ range n, F (c i) = ∑ x ∈ S, F x) {i₀ : ℕ} (hi₀ : ∀ i < n, g (c i) ≤ i₀)
    {F : T → ℝ} (h0 : ∀ x, 0 ≤ F x) (t : ℝ) :
    ∑ i ∈ range n, F (c i) * part (fun i => L (c i)) i t ≤
      ∑ x ∈ S with g x ≤ cell g c (fun i => L (c i)) n i₀ t, F x * L x := by
  have hℓ : ∀ i, 0 ≤ L (c i) := fun i => hL _
  rw [sum_filter, ← hF]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.1 hi
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (part_le hℓ i t) (h0 _)
  · rw [part_zero hℓ hi, mul_zero]
    by_contra hc
    apply h
    unfold cell
    split_ifs with h1
    · exact hg _ _ (not_lt.1 hc) h1
    · exact hi₀ i hi

/-- The blocks in cells before the present one are complete. -/
theorem le_sum_part (hL : ∀ x, 0 ≤ L x) (hg : ∀ i j, i ≤ j → j < n → g (c i) ≤ g (c j))
    (hF : ∀ F : T → ℝ, ∑ i ∈ range n, F (c i) = ∑ x ∈ S, F x) {i₀ : ℕ}
    {F : T → ℝ} (h0 : ∀ x, 0 ≤ F x) (t : ℝ) :
    ∑ x ∈ S with g x < cell g c (fun i => L (c i)) n i₀ t, F x * L x ≤
      ∑ i ∈ range n, F (c i) * part (fun i => L (c i)) i t := by
  have hℓ : ∀ i, 0 ≤ L (c i) := fun i => hL _
  rw [sum_filter, ← hF]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.1 hi
  split_ifs with h
  · rw [part_full (n := n) hℓ]
    by_contra hc
    unfold cell at h
    split_ifs at h with h1
    · exact absurd (hg _ _ (not_lt.1 hc) hi) (not_le.2 h)
    · omega
  · exact mul_nonneg (h0 _) (part_nonneg _ _)

theorem sum_part_end (hL : ∀ x, 0 ≤ L x)
    (hF : ∀ F : T → ℝ, ∑ i ∈ range n, F (c i) = ∑ x ∈ S, F x) (F : T → ℝ) :
    ∑ i ∈ range n, F (c i) * part (fun i => L (c i)) i (start (fun i => L (c i)) n) = ∑ x ∈ S, F x * L x := by
  have hℓ : ∀ i, 0 ≤ L (c i) := fun i => hL _
  rw [← hF]
  refine sum_congr rfl fun i hi => ?_
  rw [part_full (n := n) hℓ]
  rw [idx_end hℓ le_rfl]
  exact mem_range.1 hi

end cells

end TriangleGame.Steps
