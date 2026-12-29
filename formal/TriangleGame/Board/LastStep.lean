module

public import TriangleGame.Board.LastNum

/-!
# Lemma 6 (`l:last`): the movement of the tests (b), (c) in one turn
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T t s0 : ℕ} {x : Fin n}

/-- A product with the indicator of a cell. -/
theorem last_ind_step (p : Prop) [Decidable p] (i : ℕ) {a b : ℕ} (h : a ≤ b) {u v : ℝ} (hu : |u| ≤ 1)
    (hv : |v| ≤ 1) : |(if p ∧ b = i then v else 0) - if p ∧ a = i then u else 0| ≤
      ((if i ≤ b then 1 else 0) + if i + 1 ≤ b then 1 else 0) -
        ((if i ≤ a then 1 else 0) + if i + 1 ≤ a then 1 else 0) + |v - u| := by
  have h0 := last_cell_step i h
  have h1 := abs_nonneg (v - u)
  by_cases hp : p
  · simp only [hp, true_and]
    by_cases hb : b = i <;> by_cases ha : a = i <;> simp only [hb, ha, ite_true, ite_false] at h0 ⊢
    · linarith [(abs_nonneg _).trans h0]
    · rw [sub_zero] at h0 ⊢
      rw [abs_one] at h0
      linarith
    · rw [zero_sub, abs_neg] at h0 ⊢
      rw [abs_one] at h0
      linarith
    · rw [sub_zero, abs_zero] at h0 ⊢
      linarith
  · simp only [hp, false_and, ite_false, sub_zero, abs_zero]
    linarith [(abs_nonneg _).trans h0]

/-- A service of `x` changes `O^u(x)` by few vertices of a set of Maker neighbours of a `k` for which `xk` stays
open. -/
theorem last_Ou_step (hB : Basic K P T) (ht : t < T) {k : Fin n} (hk : s(x, k) ∈ op P (t + 1)) {A : Finset (Fin n)}
    (hA : A ⊆ Nt P (t + 1) k) :
    ((A ∩ (Ou K P t x \ Ou K P (t + 1) x)).card : ℝ) ≤ if x ∈ served K P t then Θn n else 0 := by
  split_ifs with h
  · refine le_trans ?_ (hB.ou_served t ht x k h hk).le
    exact_mod_cast card_le_card (inter_subset_inter_right hA)
  · rw [hB.ou_eq t ht x h]; simp

/-- `max (1 - S^{fr}_t(x,k), h̄(λ_t(x)), η)`. -/
noncomputable def lastMu (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x k : Fin n) : ℝ :=
  max (max (1 - Sfr K P s0 t x k) (K.hb (lam K P t x))) K.η

theorem lastMu_pos (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x k : Fin n) : 0 < lastMu K P s0 t x k :=
  lt_of_lt_of_le K.η_pos (le_max_right _ _)

theorem lastMu_le (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x k : Fin n) : lastMu K P s0 t x k ≤ 1 := by
  have h1 : 0 ≤ Sfr K P s0 t x k := by unfold Sfr; positivity
  have h2 : 0 ≤ lam K P t x := by unfold lam; positivity
  refine max_le (max_le (by linarith) ?_) ?_
  · linarith [K.hb_le _ h2]
  · linarith [K.η_le]

theorem lastMu_abs_le (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x k : Fin n) : |lastMu K P s0 t x k| ≤ 1 := by
  rw [abs_of_pos (lastMu_pos K P s0 t x k)]
  exact lastMu_le K P s0 t x k

theorem last_card_step {A B : Finset (Fin n)} (h : A ⊆ B) (C : Finset (Fin n)) :
    ((A ∩ C).card : ℝ) ≤ (B ∩ C).card ∧ ((B ∩ C).card : ℝ) - (A ∩ C).card ≤ B.card - A.card := by
  have h1 : ((A ∩ C).card : ℝ) ≤ (B ∩ C).card := by exact_mod_cast card_le_card (inter_subset_inter_right h)
  refine ⟨h1, ?_⟩
  have h2 : ((B \ A).card : ℝ) = B.card - A.card := by rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  have h3 : B ∩ C ⊆ (A ∩ C) ∪ (B \ A) := fun y hy => by
    simp only [mem_inter, mem_union, mem_sdiff] at hy ⊢
    tauto
  have h4 : ((B ∩ C).card : ℝ) ≤ (A ∩ C).card + (B \ A).card := by
    exact_mod_cast (card_le_card h3).trans (card_union_le _ _)
  linarith

theorem last_inter_split (A B C : Finset (Fin n)) : (A ∩ B).card ≤ (A ∩ C).card + (A ∩ (B \ C)).card := by
  refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
  simp only [mem_inter, mem_union, mem_sdiff] at hy ⊢
  tauto

/-- The movement of `max (1 - S^{fr}, h̄(λ(x)), η)` on a pair `xk` that stays open. -/
theorem lastMu_step (hB : Basic K P T) (hn : 0 < n) (hs : s0 ≤ t) (ht : t < T) {k : Fin n}
    (hk : s(x, k) ∈ op P (t + 1)) :
    |lastMu K P s0 (t + 1) x k - lastMu K P s0 t x k| ≤
      ((Nt P (t + 1) x).card / K.q n - (Nt P t x).card / K.q n) +
        if x ∈ served K P t then Θn n / K.q n else 0 := by
  have hq := last_q_pos K hn
  obtain ⟨h1, h2⟩ := last_card_step (last_Nt_mono P t.le_succ x) (Ot P s0 k)
  have h0 := last_Ou_step hB ht hk (last_Nt_mono P (hs.trans t.le_succ) k)
  have h3 : ((Nt P s0 k ∩ Ou K P (t + 1) x).card : ℝ) ≤ (Nt P s0 k ∩ Ou K P t x).card := by
    exact_mod_cast card_le_card (inter_subset_inter_left (hB.ou_anti t ht x))
  have h4 : ((Nt P s0 k ∩ Ou K P t x).card : ℝ) ≤
      (Nt P s0 k ∩ Ou K P (t + 1) x).card + (Nt P s0 k ∩ (Ou K P t x \ Ou K P (t + 1) x)).card := by
    exact_mod_cast last_inter_split _ _ _
  have h5 : (if x ∈ served K P t then Θn n / K.q n else 0) = (if x ∈ served K P t then Θn n else 0) / K.q n := by
    split_ifs <;> simp
  have h6 : (0 : ℝ) ≤ if x ∈ served K P t then Θn n else 0 := (Nat.cast_nonneg _).trans h0
  have h7 : ((Nt P t x).card : ℝ) ≤ (Nt P (t + 1) x).card := by
    exact_mod_cast card_le_card (last_Nt_mono P t.le_succ x)
  have hl : ∀ s, 0 ≤ lam K P s x := fun s => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [h5, ← sub_div, ← add_div]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_))
  · rw [sub_sub_sub_cancel_left, Sfr, Sfr, ← sub_div, abs_div, abs_of_pos hq]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  · refine (K.hb_lip _ _ (hl _) (hl _)).trans ?_
    rw [lam, lam, ← sub_div, abs_div, abs_of_pos hq, abs_of_nonneg (by linarith)]
    gcongr
    linarith

end TriangleGame
