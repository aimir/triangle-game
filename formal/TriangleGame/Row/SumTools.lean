module

public import TriangleGame.Row.Facts
public import TriangleGame.Row.Kind
public import TriangleGame.Row.SumGron

/-!
# Bounded measurable functions on `[0, x]`, and three pointwise inequalities
-/

@[expose] public section

open MeasureTheory Set

namespace TriangleGame.Row

/-- Measurable, and bounded on `[0, x]`. -/
def Nice (x : ℝ) (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ B, ∀ t ∈ Icc 0 x, |f t| ≤ B

namespace Nice

variable {x : ℝ} {f g : ℝ → ℝ}

theorem ii (hf : Nice x f) {t : ℝ} (ht : t ∈ Icc 0 x) : IntervalIntegrable f volume 0 t := by
  obtain ⟨hm, B, hB⟩ := hf
  exact SumUp.intervalIntegrable_of_bdd ht.1 hm fun s hs => hB s ⟨hs.1, hs.2.trans ht.2⟩

theorem const (c : ℝ) : Nice x fun _ => c := ⟨measurable_const, |c|, fun _ _ => le_rfl⟩

theorem of_continuous (hf : Continuous f) : Nice x f := by
  refine ⟨hf.measurable, ?_⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 x) hf.continuousOn
  exact ⟨B, fun t ht => hB t ht⟩

theorem add (hf : Nice x f) (hg : Nice x g) : Nice x fun t => f t + g t := by
  obtain ⟨hm, B, hB⟩ := hf
  obtain ⟨hm', B', hB'⟩ := hg
  exact ⟨hm.add hm', B + B', fun t ht => (abs_add_le _ _).trans (add_le_add (hB t ht) (hB' t ht))⟩

theorem neg (hf : Nice x f) : Nice x fun t => -f t := by
  obtain ⟨hm, B, hB⟩ := hf
  exact ⟨hm.neg, B, fun t ht => by rw [abs_neg]; exact hB t ht⟩

theorem sub (hf : Nice x f) (hg : Nice x g) : Nice x fun t => f t - g t := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Nice x f) (hg : Nice x g) : Nice x fun t => f t * g t := by
  obtain ⟨hm, B, hB⟩ := hf
  obtain ⟨hm', B', hB'⟩ := hg
  refine ⟨hm.mul hm', B * B', fun t ht => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB t ht) (hB' t ht) (abs_nonneg _) ((abs_nonneg _).trans (hB t ht))

theorem max (hf : Nice x f) (hg : Nice x g) : Nice x fun t => max (f t) (g t) := by
  obtain ⟨hm, B, hB⟩ := hf
  obtain ⟨hm', B', hB'⟩ := hg
  exact ⟨hm.max hm', Max.max B B', fun t ht =>
    abs_max_le_max_abs_abs.trans (max_le_max (hB t ht) (hB' t ht))⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i, Nice x (F i)) :
    Nice x fun t => ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end Nice

namespace SumUp

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A function of the partner. -/
theorem nice_comp {r : Row Ω} (hk : ∀ ω, MeasurableSet {t | r.k t = ω}) (x : ℝ) (φ : Ω → ℝ) :
    Nice x fun t => φ (r.k t) := by
  have h : (fun t => φ (r.k t)) = fun t => ∑ ω, φ ω * if r.k t = ω then (1 : ℝ) else 0 := by
    funext t; simp
  rw [h]
  refine Nice.sum _ fun ω => (Nice.const _).mul ⟨?_, 1, fun t _ => ?_⟩
  · exact Measurable.ite (hk ω) measurable_const measurable_const
  · dsimp only; split_ifs <;> simp

section pointwise

/-- `L(g) + g` is nondecreasing on `[0, 1]`, where `L(g) = g ln (1/g)`. -/
theorem negMulLog_add_mono {g g' : ℝ} (h0 : 0 ≤ g) (h : g ≤ g') (h1 : g' ≤ 1) :
    Real.negMulLog g - Real.negMulLog g' ≤ g' - g := by
  rcases h0.eq_or_lt with rfl | hg
  · have := Real.negMulLog_nonneg h h1
    simp; linarith
  · have hg' : 0 < g' := hg.trans_le h
    have h2 := Real.log_le_sub_one_of_pos (div_pos hg' hg)
    rw [Real.log_div hg'.ne' hg.ne'] at h2
    have h3 : g * (Real.log g' - Real.log g) ≤ g' - g := by
      calc g * (Real.log g' - Real.log g) ≤ g * (g' / g - 1) := mul_le_mul_of_nonneg_left h2 h0
        _ = g' - g := by field_simp
    have h4 : (g' - g) * Real.log g' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos hg'.le h1)
    simp only [Real.negMulLog]
    linarith

/-- The bracket is nondecreasing in the share `g` of the partner (Step 3, second replacement). -/
theorem br_mono {s : Side} (cs : s.Cond) {t ρ g g' : ℝ} (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (h0 : 0 ≤ g)
    (h : g ≤ g') (h1 : g' ≤ 1) : s.br t ρ g ≤ s.br t ρ g' := by
  have hga : (0 : ℝ) ≤ s.ga := by exact_mod_cast cs.ga_nonneg
  have hal1 : (0 : ℝ) < s.al1 := by exact_mod_cast cs.al1_pos
  have hle : (s.ga : ℝ) + 2 * s.al1 ≤ 1 := by exact_mod_cast cs.ga_le
  have hM : max (1 - t - ρ) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have a1 := mul_le_mul_of_nonneg_left (negMulLog_add_mono h0 h h1) hga
  have a2 : 2 * (s.al1 : ℝ) * ((g' - g) * max (1 - t - ρ) 0) ≤ 2 * s.al1 * ((g' - g) * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by linarith)) (by linarith)
  have a3 : 0 ≤ (g' - g) * (1 - (s.ga + 2 * s.al1)) := mul_nonneg (by linarith) (by linarith)
  simp only [Side.br, Side.N]
  linarith

/-- Step 2: the waste term. Here `c` is `C_t` after the normalisation, and `t - 1 + ρ + c = d_t`. -/
theorem waste_term {s : Side} (cs : s.Cond) {t ρ g c : ℝ} (h0 : 0 ≤ g) (hc : 0 ≤ c)
    (hd : 0 ≤ t - 1 + ρ + c) :
    2 * (s.al1 : ℝ) * (1 - g) * (c - max (1 - t - ρ) 0) + 2 * s.sg * max (ρ - 1 + t) 0
      ≤ 2 * s.sg * (t - 1 + ρ + c) := by
  have hal1 : (0 : ℝ) < s.al1 := by exact_mod_cast cs.al1_pos
  have hsg := cs.sg_ge
  have h2 : (s.al1 : ℝ) * (1 - g) ≤ s.sg := by nlinarith
  rcases le_total 0 (ρ - 1 + t) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : 1 - t - ρ ≤ 0)]
    have := mul_le_mul_of_nonneg_right h2 hc
    linarith
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ 1 - t - ρ)]
    have := mul_le_mul_of_nonneg_right h2 hd
    linarith

end pointwise

end SumUp

end TriangleGame.Row
