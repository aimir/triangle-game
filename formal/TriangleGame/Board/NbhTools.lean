module

public import TriangleGame.Board.Err
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tools for tests that are given by a function of ordered pairs of vertices

A test for unordered pairs is made from a function `g` of ordered pairs by `nbhSym`: the mean of `g x y` and `g y x`.
The sums of the calibration theorem then become sums over ordered pairs.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-! ### Functions of ordered pairs -/

/-- The function `(g x y + g y x) / 2` of the pair `xy`. -/
noncomputable def nbhSym (g : Fin n → Fin n → ℝ) : Pr n → ℝ :=
  Sym2.lift ⟨fun x y => (g x y + g y x) / 2, fun _ _ => congrArg (· / 2) (add_comm _ _)⟩

theorem nbhSym_mk (g : Fin n → Fin n → ℝ) (x y : Fin n) : nbhSym g s(x, y) = (g x y + g y x) / 2 := rfl

theorem abs_nbhSym_le {g : Fin n → Fin n → ℝ} {b : ℝ} (h : ∀ x y, |g x y| ≤ b) (e : Pr n) :
    |nbhSym g e| ≤ b := by
  induction e using Sym2.ind with
  | _ x y =>
    have h1 := abs_le.1 (h x y)
    have h2 := abs_le.1 (h y x)
    rw [nbhSym_mk, abs_le]
    constructor <;> linarith

theorem nbhSym_sub_le {g g' : Fin n → Fin n → ℝ} {b : ℝ} {x y : Fin n} (h1 : |g' x y - g x y| ≤ b)
    (h2 : |g' y x - g y x| ≤ b) : |nbhSym g' s(x, y) - nbhSym g s(x, y)| ≤ b := by
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  rw [nbhSym_mk, nbhSym_mk, abs_le]
  constructor <;> linarith

theorem two_mul_nbhSym {e : Pr n} (he : ¬ e.IsDiag) (g : Fin n → Fin n → ℝ) :
    2 * nbhSym g e = ∑ x, ∑ y, if s(x, y) = e then g x y else 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using he
    have h : ∀ x y : Fin n, (if s(x, y) = s(a, b) then g x y else 0) =
        (if x = a then if y = b then g x y else 0 else 0) + if x = b then if y = a then g x y else 0 else 0 := by
      intro x y
      by_cases h1 : x = a <;> by_cases h2 : y = b <;> by_cases h3 : x = b <;> by_cases h4 : y = a <;>
        simp_all
    simp only [h, sum_add_distrib]
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    rw [nbhSym_mk]
    ring

theorem two_mul_sum_nbhSym (S : Finset (Pr n)) (hS : ∀ e ∈ S, ¬ e.IsDiag) (g : Fin n → Fin n → ℝ) :
    2 * ∑ e ∈ S, nbhSym g e = ∑ x, ∑ y, if s(x, y) ∈ S then g x y else 0 := by
  rw [mul_sum, sum_congr rfl fun e he => two_mul_nbhSym (hS e he) g, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by simp

/-! ### Legal courses -/

section Legal

variable {P : Course (Pr n)} {T : ℕ}

theorem nbh_mem_op {t : ℕ} {e : Pr n} (h : e ∈ op P t) : ¬ e.IsDiag := by
  have := (mem_sdiff.1 h).1
  induction e using Sym2.ind with
  | _ a b => simpa using this

theorem nbh_op_anti {s t : ℕ} (h : s ≤ t) : op P t ⊆ op P s := Calibration.opn_anti _ _ h

theorem nbh_free_op (hL : Legal (Erdos778.boardEdges n) P T) {t : ℕ} (ht : t < T) {e : Pr n}
    (he : e ∈ (P t).free) : e ∈ op P t :=
  erase_subset _ _ (hL.cl_sub t ht (hL.free_sub t ht he))

/-- A pair that is closed in turn `s` is not open later. -/
theorem nbh_closed {s t : ℕ} (hst : s < t) {e : Pr n} (he : e ∈ insert (P s).m (P s).cl) : e ∉ op P t := by
  intro h
  exact (mem_sdiff.1 h).2 (mem_biUnion.2 ⟨s, mem_range.2 hst, he⟩)

theorem nbh_m_inj (hL : Legal (Erdos778.boardEdges n) P T) {s t : ℕ} (hs : s < T) (ht : t < T)
    (h : (P s).m = (P t).m) : s = t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact nbh_closed h1 (mem_insert_self _ _) (h ▸ hL.maker_mem t ht)
  · exact nbh_closed h1 (mem_insert_self _ _) (h ▸ hL.maker_mem s hs)

theorem nbh_free_inj (hL : Legal (Erdos778.boardEdges n) P T) {s t : ℕ} (hs : s < T) (ht : t < T) {e : Pr n}
    (h1 : e ∈ (P s).free) (h2 : e ∈ (P t).free) : s = t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact nbh_closed h (mem_insert_of_mem (hL.free_sub s hs h1)) (nbh_free_op hL ht h2)
  · exact nbh_closed h (mem_insert_of_mem (hL.free_sub t ht h2)) (nbh_free_op hL hs h1)

/-- Maker's neighbours, counted by the turns. -/
theorem nbh_sum_m (hL : Legal (Erdos778.boardEdges n) P T) {t : ℕ} (ht : t ≤ T) (x y : Fin n) :
    (∑ s ∈ range t, if s(x, y) = (P s).m then (1 : ℝ) else 0) = if y ∈ Nt P t x then 1 else 0 := by
  by_cases h : y ∈ Nt P t x
  · rw [ite_eq_left h]
    have h' : s(x, y) ∈ redAt P t := by simpa [Nt, Nb] using h
    obtain ⟨s, hs, hsm⟩ := mem_image.1 h'
    rw [sum_eq_single_of_mem s hs, ite_eq_left hsm.symm]
    intro s' hs' hne
    refine ite_eq_right fun h2 => hne ?_
    exact nbh_m_inj hL ((mem_range.1 hs').trans_le ht) ((mem_range.1 hs).trans_le ht) (h2.symm.trans hsm.symm)
  · rw [ite_eq_right h]
    refine sum_eq_zero fun s hs => ite_eq_right fun h2 => h ?_
    simp only [Nt, Nb, mem_filter, mem_univ, true_and]
    exact mem_image.2 ⟨s, hs, h2.symm⟩

/-- The two calibration inequalities, for a test that is given by a function of ordered pairs. -/
theorem nbh_calLe {K : Cst} (hL : Legal (Erdos778.boardEdges n) P T) {g : ℕ → Fin n → Fin n → ℝ} {F : Test (Pr n)}
    (hF : ∀ s, F P s = nbhSym (g s)) {b : ℝ} (h : CalLe K P F T b) :
    |∑ s ∈ range T, ((∑ x, ∑ y, if s(x, y) ∈ (P s).free then g s x y else 0) -
        (P s).free.card * ∑ x, ∑ y, if s(x, y) = (P s).m then g s x y else 0)| ≤ 2 * b ∧
    |∑ s ∈ range T, (gs K P s * (∑ x, ∑ y, if s(x, y) ∈ (P s).free then g s x y else 0) -
        (n : ℝ) / K.q n * ∑ x, ∑ y, if s(x, y) = (P s).m then g s x y else 0)| ≤ 2 * b := by
  have e1 : ∀ s ∈ range T, 2 * ∑ e ∈ (P s).free, F P s e =
      ∑ x, ∑ y, if s(x, y) ∈ (P s).free then g s x y else 0 := fun s hs => by
    rw [hF]
    exact two_mul_sum_nbhSym _ (fun e he => nbh_mem_op (nbh_free_op hL (mem_range.1 hs) he)) _
  have e2 : ∀ s ∈ range T, 2 * F P s (P s).m = ∑ x, ∑ y, if s(x, y) = (P s).m then g s x y else 0 := fun s hs => by
    rw [hF]
    exact two_mul_nbhSym (nbh_mem_op (hL.maker_mem s (mem_range.1 hs))) _
  have two : (2 : ℝ) = |2| := (abs_of_pos two_pos).symm
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.1 two_pos.le)
    nth_rw 1 [two]
    rw [← abs_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun s hs => by rw [← e1 s hs, ← e2 s hs]; ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.2 two_pos.le)
    nth_rw 1 [two]
    rw [← abs_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun s hs => by rw [← e1 s hs, ← e2 s hs]; ring

end Legal

/-! ### Families of tests with equal weights -/

/-- The family of the tests `F i` with equal weights. -/
noncomputable def nbhFam (ι : Type) [Fintype ι] (F : ι → Test (Pr n)) (hb : ∀ i P t e, |F i P t e| ≤ 1)
    (hA : ∀ i, Adapted (F i)) : TestFam n where
  ι := ι
  F := F
  w := fun _ => 1 / Fintype.card ι
  w_pos := fun i => by
    have : Nonempty ι := ⟨i⟩
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    positivity
  w_sum := by
    rw [sum_const, nsmul_eq_mul, card_univ, mul_one_div]
    exact div_self_le_one _
  bdd := hb
  adapted := hA

/-! ### The layer cake -/

/-- A sum with weights in `[0,1]` is at most the largest sum with the indicators `u < v k y`. -/
theorem nbh_layer {ι κ : Type*} [Fintype ι] [Fintype κ] (c v : ι → κ → ℝ) (hv : ∀ k y, 0 ≤ v k y ∧ v k y ≤ 1)
    (b : ℝ) (h : ∀ u : ℝ, ∑ k, |∑ y, c k y * if u < v k y then 1 else 0| ≤ b) :
    ∑ k, |∑ y, c k y * v k y| ≤ b := by
  have hm : ∀ a : ℝ, Measurable fun u : ℝ => if u < a then (1 : ℝ) else 0 := fun a =>
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hi : ∀ a : ℝ, IntervalIntegrable (fun u : ℝ => if u < a then (1 : ℝ) else 0) MeasureTheory.volume 0 1 := by
    intro a
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (hm a).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u < a <;> simp [hu]
  have hv1 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∫ u in (0 : ℝ)..1, (if u < a then (1 : ℝ) else 0) = a := by
    intro a h0 h1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
      ((hi a).mono_set (by rw [Set.uIcc_of_le h0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right h1))
      ((hi a).mono_set (by rw [Set.uIcc_of_le h1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left h0))]
    have h2 : ∫ u in (0 : ℝ)..a, (if u < a then (1 : ℝ) else 0) = ∫ u in (0 : ℝ)..a, (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le h0, intervalIntegral.integral_of_le h0,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ite_eq_left hu.2
    have h3 : ∫ u in a..(1 : ℝ), (if u < a then (1 : ℝ) else 0) = ∫ u in a..(1 : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le h1] at hu
      exact ite_eq_right (not_lt.2 hu.1)
    rw [h2, h3]
    simp
  have hi2 : ∀ k, IntervalIntegrable (fun u : ℝ => ∑ y, c k y * if u < v k y then 1 else 0)
      MeasureTheory.volume 0 1 := by
    intro k
    have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := 0) (b := 1) univ
      (f := fun y (u : ℝ) => c k y * if u < v k y then (1 : ℝ) else 0) fun y _ => (hi _).const_mul _
    convert this using 1
    ext u
    simp
  have e : ∀ k, ∑ y, c k y * v k y = ∫ u in (0 : ℝ)..1, ∑ y, c k y * if u < v k y then 1 else 0 := by
    intro k
    rw [intervalIntegral.integral_finsetSum fun y _ => (hi _).const_mul _]
    exact sum_congr rfl fun y _ => by
      rw [intervalIntegral.integral_const_mul, hv1 _ (hv k y).1 (hv k y).2]
  calc ∑ k, |∑ y, c k y * v k y|
      ≤ ∑ k, ∫ u in (0 : ℝ)..1, |∑ y, c k y * if u < v k y then 1 else 0| := by
        refine sum_le_sum fun k _ => ?_
        rw [e k]
        exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ = ∫ u in (0 : ℝ)..1, ∑ k, |∑ y, c k y * if u < v k y then 1 else 0| :=
        (intervalIntegral.integral_finsetSum fun k _ => (hi2 k).abs).symm
    _ ≤ ∫ u in (0 : ℝ)..1, b := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ (by simp) fun u _ => h u
        have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := 0) (b := 1) univ
          (f := fun k (u : ℝ) => |∑ y, c k y * if u < v k y then (1 : ℝ) else 0|) fun k _ => (hi2 k).abs
        convert this using 1
        ext u
        simp
    _ = b := by simp

/-! ### The numbers `q` and `β_n` -/

theorem nbh_sqrt_le_q (K : Cst) (n : ℕ) : √n ≤ K.q n := by
  refine le_trans (Real.sqrt_le_sqrt ?_) (Nat.le_ceil _)
  have := K.β_gt
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem nbh_q_pos (K : Cst) {n : ℕ} (hn : 0 < n) : (0 : ℝ) < K.q n :=
  lt_of_lt_of_le (Real.sqrt_pos.2 (by exact_mod_cast hn)) (nbh_sqrt_le_q K n)

theorem nbh_βn_le (K : Cst) {n : ℕ} (hn : 0 < n) : K.βn n ≤ 4 * K.β := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hβ := K.β_gt
  have h0 : (0 : ℝ) ≤ K.β * n := by positivity
  have h1 : 1 ≤ √(K.β * n) := by
    rw [Real.one_le_sqrt]
    nlinarith
  have h2 : (K.q n : ℝ) ≤ 2 * √(K.β * n) := by
    have := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (K.β * n))).le
    unfold Cst.q
    linarith
  unfold Cst.βn
  rw [div_le_iff₀ (by linarith)]
  calc (K.q n : ℝ) ^ 2 ≤ (2 * √(K.β * n)) ^ 2 := by gcongr
    _ = 4 * K.β * n := by rw [mul_pow, Real.sq_sqrt h0]; ring

theorem nbh_βn_nonneg (K : Cst) (n : ℕ) : 0 ≤ K.βn n := by unfold Cst.βn; positivity

theorem nbh_C₀_pos (K : Cst) : 0 < K.C₀ := by
  have := K.η_pos
  have := K.β_gt
  unfold Cst.C₀
  positivity

/-- `ln² n ≤ q` for large `n`. -/
theorem nbh_log_sq_le (K : Cst) : ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ Real.log n ∧ Real.log n ^ 2 ≤ K.q n := by
  have h1 := (isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).bound (c := 1) one_pos
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log n ∧ Real.log n ^ 2 ≤ K.q n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n h1 h2
    have h2 : 1 ≤ Real.log n := h2
    refine ⟨h2, le_trans ?_ (nbh_sqrt_le_q K n)⟩
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity), one_mul] at h1
    calc Real.log n ^ 2 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
      _ = √n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0, Real.sqrt_eq_rpow]
        norm_num
  exact Filter.eventually_atTop.1 h2

end TriangleGame
