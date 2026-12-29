module

public import TriangleGame.Board.PairTest

/-!
# Proposition 2 (`p:pair`) of `part2/finite.tex`: threats and free claims

For a fixed vertex `x`, Lemma 1 (`l:rep`) replaces the sums `pairA / q` over Maker's neighbourhoods by the sums
`pairB / n` over the free claims.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T : ℕ} {X Y : Finset (Fin n)} {tx : Fin n → ℕ}

/-- A condition that can only get lost with the time holds exactly at the times before its last time. -/
theorem pair_last (p : ℕ → Prop) [DecidablePred p] (hp : ∀ s t, s ≤ t → p t → p s) (T : ℕ) {t : ℕ} (ht : t ≤ T) :
    t < ((range (T + 1)).filter p).card ↔ p t := by
  constructor
  · intro h
    by_contra hn
    have : (range (T + 1)).filter p ⊆ range t := by
      intro s hs
      rw [mem_range]
      by_contra hs'
      exact hn (hp t s (not_lt.1 hs') (mem_filter.1 hs).2)
    have := card_le_card this
    rw [card_range] at this
    omega
  · intro h
    have : range (t + 1) ⊆ (range (T + 1)).filter p := by
      intro s hs
      have hs := mem_range.1 hs
      exact mem_filter.2 ⟨mem_range.2 (by omega), hp s t (by omega) h⟩
    have := card_le_card this
    rwa [card_range] at this

open Classical in
/-- Lemma 1 (`l:rep`) for the weights `W_t(x,y)`, where `y` counts as long as `p y t` holds. -/
theorem pair_rep_half (hB : Basic0 K P T) (hβ : K.βn n ≤ 2 * K.β) {ε : ℝ} (hN : NbhOk K ε P T) (x : Fin n)
    (p : Fin n → ℕ → Prop) (hp : ∀ y s t, s ≤ t → p y t → p y s) (t : Fin n → ℕ) (ht : ∀ k, t k ≤ T) :
    ∑ k, |(∑ y ∈ Nt P (t k) k, if p y (t k) then Wt K P (t k) x y else 0) / K.q n -
      (∑ y, Dt K P (t k) k y * if p y (t k) then Wt K P (t k) x y else 0) / n| ≤ Real.exp K.B * (ε * n) := by
  have hE := Real.exp_pos K.B
  have h := hN (fun y => ((range (T + 1)).filter (p y)).card)
    (fun y s => (Real.exp K.B)⁻¹ * Wt K P (min s T) x y)
    (fun y s s' hs => mul_le_mul_of_nonneg_left (pair_Wt_mono K P x y (min_le_min_right T hs)) (inv_pos.2 hE).le)
    (fun y s => ⟨mul_nonneg (inv_pos.2 hE).le (pair_Wt_pos K P _ x y).le, by
      rw [inv_mul_le_iff₀ hE, mul_one]
      exact pair_Wt_le hB hβ (min_le_right _ _) x y⟩) t t ht ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hE.le)
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← abs_of_pos hE, ← abs_mul, abs_of_pos hE]
  congr 1
  simp only [pair_last (p _) (hp _) T (ht k), min_eq_left (ht k)]
  rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum, sum_filter, sum_filter]
  congr 2
  · refine sum_congr rfl fun y _ => ?_
    split_ifs
    · field_simp
    · rfl
  · refine sum_congr rfl fun y _ => ?_
    split_ifs
    · field_simp
    · simp

/-- For a fixed vertex `x`: the threats at `xk` are predicted by the free claims, for most `k`. -/
theorem pair_rep (hB : Basic0 K P T) (hβ : K.βn n ≤ 2 * K.β) {ε : ℝ} (hN : NbhOk K ε P T) (x : Fin n)
    (t : Fin n → ℕ) (ht : ∀ k, t k ≤ T) :
    ∑ k, |pairB K X Y tx P (t k) x k / n - pairA K X Y tx P (t k) x k / K.q n| ≤ 2 * Real.exp K.B * (ε * n) := by
  classical
  have h1 := pair_rep_half hB hβ hN x (fun y s => (x ∈ X ∧ y ∈ Y ∧ s < tx x) ∧ s(x, y) ∈ op P s)
    (fun y s s' hs h => ⟨⟨h.1.1, h.1.2.1, hs.trans_lt h.1.2.2⟩, pair_op_anti P hs h.2⟩) t ht
  have h2 := pair_rep_half hB hβ hN x (fun y s => (y ∈ X ∧ x ∈ Y ∧ s < tx y) ∧ s(x, y) ∈ op P s)
    (fun y s s' hs h => ⟨⟨h.1.1, h.1.2.1, hs.trans_lt h.1.2.2⟩, pair_op_anti P hs h.2⟩) t ht
  have e : ∀ s y, pairU K X Y tx P s x y =
      (if (x ∈ X ∧ y ∈ Y ∧ s < tx x) ∧ s(x, y) ∈ op P s then Wt K P s x y else 0) +
      (if (y ∈ X ∧ x ∈ Y ∧ s < tx y) ∧ s(x, y) ∈ op P s then Wt K P s x y else 0) := by
    intro s y
    unfold pairU pairM pairH
    by_cases h1 : s(x, y) ∈ op P s <;> simp [h1, add_mul]
  have h3 := add_le_add h1 h2
  rw [← sum_add_distrib] at h3
  refine le_trans (sum_le_sum fun k _ => ?_) (h3.trans (le_of_eq (by ring)))
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  rw [abs_sub_comm]
  unfold pairA pairB
  simp only [e, mul_add, sum_add_distrib]
  congr 1
  ring_nf

/-- The sum over all free claims before the time `T`: the threats that they predict balance the growth of the
weights. -/
theorem pair_balance (hB : Basic0 K P T) (hβ : K.βn n ≤ 2 * K.β) {ε : ℝ} (hN : NbhOk K ε P T) :
    ∑ s ∈ range T, ∑ x, ∑ k, pairD K P s x k * (pairB K X Y tx P s x k / n - pairA K X Y tx P s x k / K.q n) ≤
      2 * K.C₀ * Real.exp K.B * ε * n ^ 2 := by
  have hC := (pair_C₀_pos K).le
  choose t₀ ht₀ h using pair_sum_free (P := P) hB
  have h1 : ∀ x, ∑ k, ∑ s ∈ range T, pairD K P s x k * (pairB K X Y tx P s x k / n - pairA K X Y tx P s x k / K.q n) ≤
      K.C₀ * (2 * Real.exp K.B * (ε * n)) := by
    intro x
    refine le_trans (sum_le_sum fun k _ => ?_) (le_trans (le_of_eq (mul_sum _ _ _).symm)
      (mul_le_mul_of_nonneg_left (pair_rep (X := X) (Y := Y) (tx := tx) hB hβ hN x (t₀ x) (ht₀ x)) hC))
    refine le_trans (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (le_abs_self _) (pairD_nonneg K P s x k)) ?_
    exact h x k (fun s => |pairB K X Y tx P s x k / n - pairA K X Y tx P s x k / K.q n|) fun s => abs_nonneg _
  rw [sum_comm]
  refine le_trans (sum_le_sum fun x _ => ?_) (?_ : ∑ _x : Fin n, K.C₀ * (2 * Real.exp K.B * (ε * n)) ≤ _)
  · rw [sum_comm]
    exact h1 x
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq; ring

end TriangleGame
