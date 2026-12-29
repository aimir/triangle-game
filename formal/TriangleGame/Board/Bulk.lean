module

public import TriangleGame.Board.BulkTests

/-!
# The bulk statements for the free claims and for the threats (Lemma `B:bulk` of the text)
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T : ℕ}

theorem nbh_sum_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    ∑ x ∈ S, f x = ∑ x, (if x ∈ S then 1 else 0) * f x := by simp

theorem nbh_sum_range {s T : ℕ} (h : s ≤ T) (f : ℕ → ℝ) :
    ∑ t ∈ range s, f t = ∑ t ∈ range T, (if t < s then 1 else 0) * f t := by
  have e : range s = (range T).filter fun t => t < s := by
    ext t
    simp only [mem_range, mem_filter]
    omega
  rw [e, sum_filter]
  simp

theorem bulkG_one (R : ℕ) (X Y : Finset (Fin n)) (s₀ i j t : ℕ) (x y : Fin n) :
    bulkG K R X Y s₀ i j 1 P t x y = bulkG K R X Y s₀ i j 0 P t x y * (1 - min 1 (St K P t x y)) := by
  simp only [bulkG, bulkH, one_ne_zero, ite_true, ite_false]
  ring

theorem nbh_St_le {t : ℕ} (hB : Basic0 K P T) (ht : t < T) {x y : Fin n} (h : s(x, y) ∈ op P t) :
    min 1 (St K P t x y) = St K P t x y := by
  have h1 := (le_max_right _ _).trans (hB.hyp t ht x y h)
  have h2 := K.η_pos
  exact min_eq_right (by linarith)

/-- The balance of the free claims. -/
theorem bulk_free (hB : Basic K P T) (hn : 1 ≤ n) {R : ℕ} {X Y : Finset (Fin n)} {s₀ i j : ℕ} (hs : s₀ ≤ T)
    {F₀ F₁ : Test (Pr n)} (hF₀ : ∀ s, F₀ P s = nbhSym (bulkG K R X Y s₀ i j 0 P s))
    (hF₁ : ∀ s, F₁ P s = nbhSym (bulkG K R X Y s₀ i j 1 P s)) {b : ℝ} (h₀ : CalLe K P F₀ T b)
    (h₁ : CalLe K P F₁ T b) :
    n * |∑ x ∈ X, DelF K R P s₀ Y x i j| ≤ (1 + 4 * K.β) * (2 * b) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq := nbh_q_pos K hn
  have c0 := (nbh_calLe hB.legal hF₀ h₀).1
  have c1 := (nbh_calLe hB.legal hF₁ h₁).2
  have hb : 0 ≤ 2 * b := (abs_nonneg _).trans c1
  -- the balance is a sum over the free claims
  have e1 : n * ∑ x ∈ X, DelF K R P s₀ Y x i j = ∑ t ∈ range T,
      ((∑ x, ∑ y, if s(x, y) ∈ (P t).free then bulkG K R X Y s₀ i j 0 P t x y else 0) -
        K.βn n * (gs K P t * ∑ x, ∑ y, if s(x, y) ∈ (P t).free then bulkG K R X Y s₀ i j 1 P t x y else 0)) := by
    simp only [DelF]
    rw [← sum_div, mul_div_cancel₀ _ hn0.ne', nbh_sum_mem]
    simp only [nbh_sum_mem Y, nbh_sum_range hs, mul_sum, ← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hf : s(x, y) ∈ (P t).free
    · simp only [hf, true_and, ite_true, bulkG_one,
        nbh_St_le hB.toBasic0 (mem_range.1 ht) (nbh_free_op hB.legal (mem_range.1 ht) hf)]
      simp only [bulkG, bulkH, cellInd, ite_true]
      by_cases h1 : cl K R P t x = i <;> by_cases h2 : cl K R P t y = j <;>
        simp only [h1, h2, and_true, and_false, ite_true, ite_false] <;> ring
    · simp [hf]
  -- the number of the free claims
  have e2 : ∀ t ∈ range T,
      ((P t).free.card : ℝ) * (∑ x, ∑ y, if s(x, y) = (P t).m then bulkG K R X Y s₀ i j 0 P t x y else 0) =
      K.q n * ∑ x, ∑ y, if s(x, y) = (P t).m then bulkG K R X Y s₀ i j 1 P t x y else 0 := by
    intro t ht
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hm : s(x, y) = (P t).m
    · have ho := hB.legal.maker_mem t (mem_range.1 ht)
      rw [← hm] at ho
      rw [ite_eq_left hm, ite_eq_left hm, hB.free_eq t (mem_range.1 ht) x y hm.symm, bulkG_one,
        nbh_St_le hB.toBasic0 (mem_range.1 ht) ho]
      ring
    · simp [hm]
  have e3 : K.βn n * ((n : ℝ) / K.q n) = K.q n := by
    unfold Cst.βn
    field_simp
  have e4 : n * ∑ x ∈ X, DelF K R P s₀ Y x i j =
      ∑ t ∈ range T, ((∑ x, ∑ y, if s(x, y) ∈ (P t).free then bulkG K R X Y s₀ i j 0 P t x y else 0) -
        (P t).free.card * ∑ x, ∑ y, if s(x, y) = (P t).m then bulkG K R X Y s₀ i j 0 P t x y else 0) -
      K.βn n * ∑ t ∈ range T,
        (gs K P t * (∑ x, ∑ y, if s(x, y) ∈ (P t).free then bulkG K R X Y s₀ i j 1 P t x y else 0) -
        (n : ℝ) / K.q n * ∑ x, ∑ y, if s(x, y) = (P t).m then bulkG K R X Y s₀ i j 1 P t x y else 0) := by
    rw [e1, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [e2 t ht, mul_sub, ← mul_assoc (K.βn n) ((n : ℝ) / K.q n), e3]
    ring
  rw [show ∀ x : ℝ, n * |x| = |n * x| from fun x => by rw [abs_mul, abs_of_pos hn0], e4]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (nbh_βn_nonneg K n), add_mul, one_mul]
  exact add_le_add c0 (mul_le_mul (nbh_βn_le K hn) c1 (abs_nonneg _) (by linarith [K.β_gt]))

/-- The difference of the two sides of Lemma `B:rep` for the vertex `k` and the set `O_t(x) ∩ Y`. -/
noncomputable def bulkD (K : Cst) (P : Course (Pr n)) (Y : Finset (Fin n)) (t : ℕ) (x k : Fin n) : ℝ :=
  ((Nt P t k ∩ Ot P t x ∩ Y).card : ℝ) / K.q n - (∑ y ∈ Ot P t x ∩ Y, Dt K P t k y) / n

/-- Lemma `B:rep` for the vertex `x`, at the times of the free claims `xk`. -/
theorem bulk_nbh (hB : Basic K P T) {ε : ℝ} (hN : NbhOk K ε P T) (Y : Finset (Fin n)) (x : Fin n) :
    ∑ k, ∑ t ∈ range T, (if s(x, k) ∈ (P t).free then |bulkD K P Y t x k| else 0) ≤ ε * n := by
  classical
  -- the times at which the pairs at `x` are closed
  have hr : ∀ y, ∃ r, ∀ t ≤ T, (t < r ↔ y ∈ Ot P t x ∩ Y) := by
    intro y
    by_cases hy : y ∈ Y
    · by_cases h : ∃ t, y ∉ Ot P t x
      · refine ⟨Nat.find h, fun t _ => ⟨fun h1 => mem_inter.2 ⟨not_not.1 (Nat.find_min h h1), hy⟩, fun h1 => ?_⟩⟩
        by_contra h2
        exact Nat.find_spec h (nbh_Ot_anti P x (not_lt.1 h2) (mem_inter.1 h1).1)
      · push Not at h
        exact ⟨T + 1, fun t ht => ⟨fun _ => mem_inter.2 ⟨h t, hy⟩, fun _ => by omega⟩⟩
    · exact ⟨0, fun t _ => ⟨fun h => absurd h t.not_lt_zero, fun h => absurd (mem_inter.1 h).2 hy⟩⟩
  choose r hr using hr
  -- the turn of the free claim `xk`
  have ht : ∀ k, ∃ t ≤ T, ∀ s < T, s(x, k) ∈ (P s).free → s = t := by
    intro k
    by_cases h : ∃ t < T, s(x, k) ∈ (P t).free
    · obtain ⟨t, ht, h⟩ := h
      exact ⟨t, ht.le, fun s hs hf => nbh_free_inj hB.legal hs ht hf h⟩
    · push Not at h
      exact ⟨0, T.zero_le, fun s hs hf => absurd hf (h s hs)⟩
  choose t ht1 ht2 using ht
  refine le_trans (sum_le_sum fun k _ => ?_) (hN r (fun _ _ => 1) (fun _ => monotone_const) (by simp) t t ht1 ht1)
  have e : (∑ y ∈ (Nt P (t k) k).filter (fun y => t k < r y), (1 : ℝ)) / K.q n -
      (∑ y ∈ univ.filter (fun y => t k < r y), Dt K P (t k) k y * 1) / n = bulkD K P Y (t k) x k := by
    have e1 : (Nt P (t k) k).filter (fun y => t k < r y) = Nt P (t k) k ∩ Ot P (t k) x ∩ Y := by
      ext y
      rw [mem_filter, hr y _ (ht1 k), inter_assoc, mem_inter (s₁ := Nt P (t k) k)]
    have e2 : univ.filter (fun y => t k < r y) = Ot P (t k) x ∩ Y := by
      ext y
      rw [mem_filter, hr y _ (ht1 k)]
      simp
    rw [e1, e2]
    simp [bulkD]
  rw [e]
  by_cases h : t k < T
  · rw [sum_eq_single_of_mem (t k) (mem_range.2 h) fun s hs hne =>
      ite_eq_right fun hf => hne (ht2 k s (mem_range.1 hs) hf)]
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  · rw [sum_eq_zero fun s hs => ite_eq_right fun hf => h (ht2 k s (mem_range.1 hs) hf ▸ mem_range.1 hs)]
    exact abs_nonneg _

/-- The number of pairs that are closed by a play at `x`. -/
theorem nbh_hitBy (P : Course (Pr n)) (Y : Finset (Fin n)) (t : ℕ) (x : Fin n) :
    ((hitBy P t x ∩ Y).card : ℝ) =
      ∑ k, if s(x, k) = (P t).m then ((Nt P t k ∩ Ot P t x ∩ Y).card : ℝ) else 0 := by
  by_cases h : ∃ k, s(x, k) = (P t).m
  · obtain ⟨k, hk⟩ := h
    have hu : ∀ k', s(x, k') = (P t).m → k' = k := fun k' h' => Sym2.congr_right.1 (h'.trans hk.symm)
    rw [sum_eq_single_of_mem k (mem_univ k) fun k' _ hne => ite_eq_right fun h' => hne (hu k' h'), ite_eq_left hk]
    congr 3
    ext y
    simp only [hitBy, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k', h1, h2⟩
      rwa [← hu k' h1.symm]
    · exact fun h2 => ⟨k, hk.symm, h2⟩
  · push Not at h
    rw [sum_eq_zero fun k _ => ite_eq_right (h k)]
    have : hitBy P t x = ∅ := by
      refine filter_eq_empty_iff.2 fun y _ => ?_
      rintro ⟨k, h1, -⟩
      exact h k h1.symm
    simp [this]

theorem bulkG_two (hB : Basic K P T) (hn : 1 ≤ n) (R : ℕ) (X Y : Finset (Fin n)) (s₀ i j : ℕ) {t : ℕ} (ht : t ≤ T)
    (x k : Fin n) :
    K.Λ * K.q n * bulkG K R X Y s₀ i j 2 P t x k = (if x ∈ X then 1 else 0) * ((if t < s₀ then 1 else 0) *
      cellInd K R i P t x) * ((Nt P t k ∩ Ot P t x ∩ Y).card : ℝ) := by
  have hq := nbh_q_pos K hn
  have hC := nbh_C₀_pos K
  have hΛ : 0 < K.Λ := by unfold Cst.Λ; positivity
  have h1 : ((Nt P t k ∩ Ot P t x ∩ Y).card : ℝ) ≤ K.Λ * K.q n := by
    refine le_trans ?_ (hB.deg t ht k)
    exact_mod_cast card_le_card (inter_subset_left.trans inter_subset_left)
  have h2 : ((Nt P t k ∩ Ot P t x ∩ Y).card : ℝ) / (K.Λ * K.q n) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  have h3 : (2 : Fin 3) ≠ 0 := by decide
  have h4 : (2 : Fin 3) ≠ 1 := by decide
  simp only [bulkG, bulkH, h3, h4, ite_false, min_eq_right h2]
  field_simp

/-- The balance of the threats. -/
theorem bulk_threat (hB : Basic K P T) (hn : 1 ≤ n) {ε : ℝ} (hN : NbhOk K ε P T) {R : ℕ} {X Y : Finset (Fin n)}
    {s₀ i j : ℕ} (hs : s₀ ≤ T) {F : Test (Pr n)} (hF : ∀ s, F P s = nbhSym (bulkG K R X Y s₀ i j 2 P s)) {b : ℝ}
    (h : CalLe K P F T b) :
    n * |∑ x ∈ X, DelA K R P s₀ Y x i| ≤ 4 * K.β * (K.Λ * (2 * b) + K.C₀ * (ε * n ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq := nbh_q_pos K hn
  have hC := nbh_C₀_pos K
  have hΛ : 0 < K.Λ := by unfold Cst.Λ; positivity
  have hβ := nbh_βn_nonneg K n
  have c1 := (nbh_calLe hB.legal hF h).2
  set w : ℕ → Fin n → ℝ := fun t x => (if x ∈ X then 1 else 0) * ((if t < s₀ then 1 else 0) * cellInd K R i P t x)
    with hw
  have hw1 : ∀ t x, |w t x| ≤ 1 := fun t x =>
    nbh_abs_mul_le (nbh_abs_ite _) (nbh_abs_mul_le (nbh_abs_ite _) (nbh_abs_ite _))
  -- the part of the plays
  have e1 : ∀ t ∈ range T, K.Λ * K.q n * (∑ x, ∑ k, if s(x, k) = (P t).m then bulkG K R X Y s₀ i j 2 P t x k else 0) =
      ∑ x, w t x * (hitBy P t x ∩ Y).card := by
    intro t ht
    simp only [nbh_hitBy, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
    split_ifs
    · exact bulkG_two hB hn R X Y s₀ i j (mem_range.1 ht).le x k
    · simp
  -- the part of the free claims
  have e2 : ∀ t ∈ range T, K.Λ * K.q n * (∑ x, ∑ k, if s(x, k) ∈ (P t).free then bulkG K R X Y s₀ i j 2 P t x k else 0) =
      ∑ x, w t x * ∑ k, if s(x, k) ∈ (P t).free then ((Nt P t k ∩ Ot P t x ∩ Y).card : ℝ) else 0 := by
    intro t ht
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
    split_ifs
    · exact bulkG_two hB hn R X Y s₀ i j (mem_range.1 ht).le x k
    · simp
  have e3 : n * ∑ x ∈ X, DelA K R P s₀ Y x i = ∑ t ∈ range T, ∑ x, w t x * (((hitBy P t x ∩ Y).card : ℝ) -
      K.βn n / n * ∑ k, if s(x, k) ∈ (P t).free then gs K P t * ∑ y ∈ Ot P t x ∩ Y, Dt K P t k y else 0) := by
    simp only [DelA]
    rw [← sum_div, mul_div_cancel₀ _ hn0.ne', nbh_sum_mem]
    simp only [nbh_sum_range hs]
    simp only [mul_sum (range T)]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
    simp only [hw, cellInd]
    by_cases h1 : cl K R P t x = i <;> simp only [h1, ite_true, ite_false]
    · ring
    · ring
  have e4 : n * ∑ x ∈ X, DelA K R P s₀ Y x i = -(K.βn n * (K.Λ * ∑ t ∈ range T,
        (gs K P t * (∑ x, ∑ k, if s(x, k) ∈ (P t).free then bulkG K R X Y s₀ i j 2 P t x k else 0) -
        (n : ℝ) / K.q n * ∑ x, ∑ k, if s(x, k) = (P t).m then bulkG K R X Y s₀ i j 2 P t x k else 0))) +
      K.βn n * ∑ t ∈ range T, ∑ x, w t x * ∑ k, if s(x, k) ∈ (P t).free then gs K P t * bulkD K P Y t x k else 0 := by
    rw [e3, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have a1 : K.βn n * (K.Λ * (gs K P t * (∑ x, ∑ k, if s(x, k) ∈ (P t).free then bulkG K R X Y s₀ i j 2 P t x k else 0) -
        (n : ℝ) / K.q n * ∑ x, ∑ k, if s(x, k) = (P t).m then bulkG K R X Y s₀ i j 2 P t x k else 0)) =
        K.βn n / K.q n * gs K P t * (K.Λ * K.q n *
          ∑ x, ∑ k, if s(x, k) ∈ (P t).free then bulkG K R X Y s₀ i j 2 P t x k else 0) -
        K.Λ * K.q n * ∑ x, ∑ k, if s(x, k) = (P t).m then bulkG K R X Y s₀ i j 2 P t x k else 0 := by
      unfold Cst.βn
      field_simp
    rw [a1, e1 t ht, e2 t ht]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_neg_distrib, ← sum_add_distrib, mul_sub]
    refine sum_congr rfl fun x _ => ?_
    have a2 : ∀ k, (if s(x, k) ∈ (P t).free then gs K P t * bulkD K P Y t x k else 0) =
        gs K P t / K.q n * (if s(x, k) ∈ (P t).free then ((Nt P t k ∩ Ot P t x ∩ Y).card : ℝ) else 0) -
        1 / n * (if s(x, k) ∈ (P t).free then ∑ y ∈ Ot P t x ∩ Y, gs K P t * Dt K P t k y else 0) := by
      intro k
      split_ifs
      · rw [bulkD, ← mul_sum]
        ring
      · simp
    simp only [a2, mul_sub, sum_sub_distrib]
    simp only [← mul_sum]
    ring
  -- the error
  have e5 : |∑ t ∈ range T, ∑ x, w t x * ∑ k, if s(x, k) ∈ (P t).free then gs K P t * bulkD K P Y t x k else 0| ≤
      K.C₀ * (ε * n ^ 2) := by
    calc |∑ t ∈ range T, ∑ x, w t x * ∑ k, if s(x, k) ∈ (P t).free then gs K P t * bulkD K P Y t x k else 0|
        ≤ ∑ t ∈ range T, ∑ x, ∑ k, if s(x, k) ∈ (P t).free then K.C₀ * |bulkD K P Y t x k| else 0 := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
          rw [abs_mul]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hw1 t x)).trans ?_
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
          split_ifs
          · rw [abs_mul, abs_of_pos (hB.gs_pos t (mem_range.1 ht))]
            exact mul_le_mul_of_nonneg_right (hB.gs_le t (mem_range.1 ht)) (abs_nonneg _)
          · simp
      _ = K.C₀ * ∑ x, ∑ k, ∑ t ∈ range T, if s(x, k) ∈ (P t).free then |bulkD K P Y t x k| else 0 := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun k _ => sum_congr rfl fun t _ => by split_ifs <;> simp
      _ ≤ K.C₀ * ∑ x : Fin n, ε * n := by
          gcongr with x
          exact bulk_nbh hB hN Y x
      _ = K.C₀ * (ε * n ^ 2) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [show ∀ x : ℝ, n * |x| = |n * x| from fun x => by rw [abs_mul, abs_of_pos hn0], e4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_pos hΛ, ← mul_add]
  have a3 : K.Λ * |∑ t ∈ range T,
        (gs K P t * (∑ x, ∑ k, if s(x, k) ∈ (P t).free then bulkG K R X Y s₀ i j 2 P t x k else 0) -
        (n : ℝ) / K.q n * ∑ x, ∑ k, if s(x, k) = (P t).m then bulkG K R X Y s₀ i j 2 P t x k else 0)| ≤
      K.Λ * (2 * b) := mul_le_mul_of_nonneg_left c1 hΛ.le
  refine mul_le_mul (nbh_βn_le K hn) (add_le_add a3 e5) (by positivity) (by linarith [K.β_gt])

/-- Lemma `B:bulk` of the text, with the family of tests written out. -/
theorem bulkOk_fam (K : Cst) (R : ℕ) : ∀ ε > 0, ∃ ε' > 0, ∃ N₀, ∀ n ≥ N₀,
    ∀ (P : Course (Pr n)) (T : ℕ), Basic K P T → NbhOk K ε' P T → (bulkFam K R n).Cal K P T → BulkOk K R ε P T := by
  intro ε hε
  have hβ := K.β_gt
  have hC := nbh_C₀_pos K
  have hΛ : 0 < K.Λ := by unfold Cst.Λ; positivity
  have hD : 0 < 2 * (1 + 4 * K.β) + 16 * K.β * K.Λ := by positivity
  set ε₁ := ε / (2 * (1 + 4 * K.β) + 16 * K.β * K.Λ) with hε₁
  have h1 : 0 < ε₁ := by positivity
  have h2 : ε₁ * (2 * (1 + 4 * K.β) + 16 * K.β * K.Λ) = ε := div_mul_cancel₀ _ hD.ne'
  obtain ⟨N₀, h₀⟩ := bulk_calLe K R h1
  refine ⟨ε / (8 * K.β * K.C₀), by positivity, N₀, fun n hn P T hB hN hc X Y s₀ hs i j => ?_⟩
  obtain ⟨hn1, h₀⟩ := h₀ n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h₀ := h₀ P T hB hc X Y s₀ hs
  have hz : 0 ≤ ε * n := by positivity
  constructor
  · by_cases hij : i ≤ bulkM K R ∧ j ≤ bulkM K R
    · obtain ⟨F₀, hF₀, hc₀⟩ := h₀ i hij.1 j hij.2 0
      obtain ⟨F₁, hF₁, hc₁⟩ := h₀ i hij.1 j hij.2 1
      have h := bulk_free hB hn1 hs hF₀ hF₁ hc₀ hc₁
      refine le_of_mul_le_mul_left (h.trans ?_) hn0
      have : 0 ≤ 16 * K.β * K.Λ * (ε₁ * n ^ 2) := by positivity
      calc (1 + 4 * K.β) * (2 * (ε₁ * n ^ 2)) ≤ ε₁ * (2 * (1 + 4 * K.β) + 16 * K.β * K.Λ) * n ^ 2 := by linarith
        _ = n * (ε * n) := by rw [h2]; ring
    · have : ∀ x ∈ X, DelF K R P s₀ Y x i j = 0 := by
        intro x _
        unfold DelF
        rw [sum_eq_zero, zero_div]
        intro t ht
        refine sum_eq_zero fun y _ => ite_eq_right ?_
        rintro ⟨-, rfl, rfl⟩
        have ht' := (mem_range.1 ht).le.trans hs
        exact hij ⟨cl_le_bulkM hB.toBasic0 ht' x, cl_le_bulkM hB.toBasic0 ht' y⟩
      rw [sum_eq_zero this, abs_zero]
      exact hz
  · by_cases hi : i ≤ bulkM K R
    · obtain ⟨F, hF, hc⟩ := h₀ i hi 0 (Nat.zero_le _) 2
      have h := bulk_threat hB hn1 hN hs hF hc
      refine le_of_mul_le_mul_left (h.trans ?_) hn0
      have a1 : 4 * K.β * (K.C₀ * (ε / (8 * K.β * K.C₀) * n ^ 2)) = ε / 2 * n ^ 2 := by
        field_simp
        ring
      have a2 : 0 ≤ (1 + 4 * K.β) * (ε₁ * n ^ 2) := by positivity
      have a3 : (ε₁ * (2 * (1 + 4 * K.β) + 16 * K.β * K.Λ)) * n ^ 2 = ε * n ^ 2 := by rw [h2]
      calc 4 * K.β * (K.Λ * (2 * (ε₁ * n ^ 2)) + K.C₀ * (ε / (8 * K.β * K.C₀) * n ^ 2)) ≤ ε * n ^ 2 := by
            rw [mul_add, a1]
            linarith
        _ = n * (ε * n) := by ring
    · have : ∀ x ∈ X, DelA K R P s₀ Y x i = 0 := by
        intro x _
        unfold DelA
        rw [sum_eq_zero, zero_div]
        intro t ht
        refine ite_eq_right ?_
        rintro rfl
        exact hi (cl_le_bulkM hB.toBasic0 ((mem_range.1 ht).le.trans hs) x)
      rw [sum_eq_zero this, abs_zero]
      exact hz

end TriangleGame
