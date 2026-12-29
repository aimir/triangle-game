module

public import TriangleGame.Board.NbhTools

/-!
# The tests for Maker's neighbourhoods (Lemma `l:rep` of `part2/finite.tex`)
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-- The function of the test. Every vertex `k` has two times `t k`, `t' k` and a number `σ k` (a sign), and every
vertex `y` belongs to the set at the times from `a y` to `r y - 1`. -/
noncomputable def nbhG (a r t t' : Fin n → ℕ) (σ : Fin n → ℝ) (s : ℕ) (k y : Fin n) : ℝ :=
  if s < t k ∧ a y ≤ t' k ∧ t' k < r y then σ k else 0

theorem abs_nbhG_le {a r t t' : Fin n → ℕ} {σ : Fin n → ℝ} (hσ : ∀ k, |σ k| ≤ 1) (s : ℕ) (k y : Fin n) :
    |nbhG a r t t' σ s k y| ≤ 1 := by
  unfold nbhG
  split_ifs
  · exact hσ k
  · simp

/-- A test of this kind changes only at the times `t k`. -/
theorem nbhG_move {a r t t' : Fin n → ℕ} {σ : Fin n → ℝ} (hσ : ∀ k, |σ k| ≤ 1) (s : ℕ) (k y : Fin n) :
    |nbhG a r t t' σ (s + 1) k y - nbhG a r t t' σ s k y| ≤ ∑ k, if s + 1 = t k then (1 : ℝ) else 0 := by
  refine le_trans ?_ (single_le_sum (f := fun k => if s + 1 = t k then (1 : ℝ) else 0)
    (fun k _ => by split_ifs <;> norm_num) (mem_univ k))
  have := hσ k
  unfold nbhG
  by_cases h1 : s + 1 = t k
  · rw [ite_eq_right (fun h => by omega)]
    simp only [h1, ite_true]
    split_ifs
    · simpa using this
    · simp
  · have : s + 1 < t k ↔ s < t k := by omega
    simp [this, h1]

theorem nbhG_vsum {P : Course (Pr n)} {T : ℕ} {a r t t' : Fin n → ℕ} {σ : Fin n → ℝ} (hσ : ∀ k, |σ k| ≤ 1)
    {F : Test (Pr n)} (hF : ∀ s, F P s = nbhSym (nbhG a r t t' σ s)) :
    Vsum (Erdos778.boardEdges n) P F T ≤ n := by
  refine (Vsum_le _ P F T (fun s => ∑ k, if s + 1 = t k then (1 : ℝ) else 0)
    (fun s _ => sum_nonneg fun k _ => by split_ifs <;> norm_num) ?_).trans ?_
  · intro s _ e _
    rw [hF, hF]
    induction e using Sym2.ind with
    | _ x y => exact nbhSym_sub_le (nbhG_move hσ s x y) (nbhG_move hσ s y x)
  · rw [sum_comm]
    refine (sum_le_card_nsmul univ _ 1 fun k _ => ?_).trans (by simp)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : ((range T).filter fun s => s + 1 = t k).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      have := (mem_filter.1 hx).2
      have := (mem_filter.1 hy).2
      omega
    exact_mod_cast this

/-- What the second calibration inequality says for such a test. -/
theorem nbhG_cal {K : Cst} {P : Course (Pr n)} {T : ℕ} (hL : Legal (Erdos778.boardEdges n) P T)
    {a r t t' : Fin n → ℕ} {σ : Fin n → ℝ} (ht : ∀ k, t k ≤ T)
    {F : Test (Pr n)} (hF : ∀ s, F P s = nbhSym (nbhG a r t t' σ s)) {b : ℝ} (h : CalLe K P F T b) :
    |∑ k, σ k * ∑ y, (if a y ≤ t' k ∧ t' k < r y then
      Dt K P (t k) k y - (n : ℝ) / K.q n * (if y ∈ Nt P (t k) k then 1 else 0) else 0)| ≤ 2 * b := by
  refine le_trans (le_of_eq ?_) (nbh_calLe hL hF h).2
  congr 1
  simp only [mul_sum, ← sum_sub_distrib]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  symm
  by_cases hy : a y ≤ t' k ∧ t' k < r y
  · rw [ite_eq_left hy, ← nbh_sum_m hL (ht k), Dt, mul_sum, ← sum_sub_distrib, mul_sum]
    have e : range (t k) = (range T).filter fun s => s < t k := by
      ext s
      have := ht k
      simp only [mem_range, mem_filter]
      omega
    rw [e, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    simp only [nbhG, hy, and_self, and_true]
    split_ifs <;> ring
  · rw [ite_eq_right hy, mul_zero]
    symm
    refine sum_eq_zero fun s _ => ?_
    simp [nbhG, hy]

/-- The parameters of one vertex. -/
abbrev NbhPar (n : ℕ) := Fin (n ^ 2 + 2) × Fin (n ^ 2 + 2) × Fin (n ^ 2 + 2) × Fin (n ^ 2 + 2) × Bool

/-- The tests: there is one for every choice of the parameters of all vertices. -/
noncomputable def nbhTest (p : Fin n → NbhPar n) : Test (Pr n) := fun _ s =>
  nbhSym (nbhG (fun k => (p k).1) (fun k => (p k).2.1) (fun k => (p k).2.2.1) (fun k => (p k).2.2.2.1)
    (fun k => if (p k).2.2.2.2 then 1 else -1) s)

theorem nbh_sign (b : Bool) : |if b then (1 : ℝ) else -1| ≤ 1 := by cases b <;> simp

/-- The family of the tests. -/
noncomputable def nbhRepFam (n : ℕ) : TestFam n :=
  nbhFam (Fin n → NbhPar n) nbhTest (fun _ _ s => abs_nbhSym_le (abs_nbhG_le (fun _ => nbh_sign _) s))
    fun _ _ _ _ _ => rfl

theorem nbh_card_log {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Fintype.card (Fin n → NbhPar n)) ≤ 13 * n * Real.log n := by
  have h1 : Fintype.card (Fin n → NbhPar n) = ((n ^ 2 + 2) * ((n ^ 2 + 2) * ((n ^ 2 + 2) * ((n ^ 2 + 2) * 2)))) ^ n := by
    simp
  have h2 : (n ^ 2 + 2) * ((n ^ 2 + 2) * ((n ^ 2 + 2) * ((n ^ 2 + 2) * 2))) ≤ n ^ 13 := by
    have h3 : n ^ 2 + 2 ≤ n ^ 3 := by nlinarith [mul_le_mul hn hn (by norm_num) (by omega)]
    calc (n ^ 2 + 2) * ((n ^ 2 + 2) * ((n ^ 2 + 2) * ((n ^ 2 + 2) * 2)))
        ≤ n ^ 3 * (n ^ 3 * (n ^ 3 * (n ^ 3 * n))) := by gcongr
      _ = n ^ 13 := by ring
  have h0 : 0 < n := by omega
  calc Real.log (Fintype.card (Fin n → NbhPar n)) ≤ Real.log (((n : ℝ) ^ 13) ^ n) := by
        refine Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) ?_
        rw [h1]
        exact_mod_cast Nat.pow_le_pow_left h2 n
    _ = 13 * n * Real.log n := by
        rw [Real.log_pow, Real.log_pow]
        push_cast
        ring

/-- A nondecreasing function of the time exceeds the number `u` from some time on. -/
theorem nbh_threshold (φ : ℕ → ℝ) (hφ : Monotone φ) (u : ℝ) (m : ℕ) :
    ∃ a ≤ m + 1, ∀ τ ≤ m, (u < φ τ ↔ a ≤ τ) := by
  classical
  by_cases h : ∃ a, a ≤ m ∧ u < φ a
  · obtain ⟨h1, h2⟩ := Nat.find_spec h
    refine ⟨Nat.find h, h1.trans m.le_succ, fun τ hτ => ⟨fun h3 => Nat.find_min' h ⟨hτ, h3⟩, fun h3 => ?_⟩⟩
    exact h2.trans_le (hφ h3)
  · refine ⟨m + 1, le_rfl, fun τ hτ => ⟨fun h3 => absurd ⟨τ, hτ, h3⟩ h, fun h3 => ?_⟩⟩
    omega

/-- Lemma 1 (`l:rep`) of `part2/finite.tex`, with the family of tests written out. -/
theorem nbhOk_fam (K : Cst) : ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ),
    Basic0 K P T → (nbhRepFam n).Cal K P T → NbhOk K ε P T := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := cal_bulk K 13 (half_pos hε)
  obtain ⟨N₂, h₂⟩ := nbh_log_sq_le K
  refine ⟨max (max N₁ N₂) 2, fun n hn P T hB hC r φ hφ hφ1 t t' ht ht' => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hl1, hl2⟩ := h₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq := nbh_q_pos K (by omega : 0 < n)
  have hT := hB.turns'
  -- the coefficients
  set c : Fin n → Fin n → ℝ := fun k y => if t' k < r y then
    (if y ∈ Nt P (t k) k then 1 else 0) / (K.q n : ℝ) - Dt K P (t k) k y / n else 0 with hc
  have e1 : ∀ k, (∑ y ∈ (Nt P (t k) k).filter (fun y => t' k < r y), φ y (t' k)) / K.q n -
      (∑ y ∈ univ.filter (fun y => t' k < r y), Dt K P (t k) k y * φ y (t' k)) / n =
      ∑ y, c k y * φ y (t' k) := by
    intro k
    have : (Nt P (t k) k).filter (fun y => t' k < r y) =
        univ.filter fun y => t' k < r y ∧ y ∈ Nt P (t k) k := by
      ext y; simp [and_comm]
    rw [this, sum_filter, sum_filter, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [hc]
    by_cases h1 : t' k < r y <;> by_cases h2 : y ∈ Nt P (t k) k <;> simp [h1, h2] <;> ring
  rw [sum_congr rfl fun k _ => by rw [e1 k]]
  refine nbh_layer c (fun k y => φ y (t' k)) (fun k y => hφ1 y _) _ fun u => ?_
  choose a ha1 ha2 using fun y => nbh_threshold (φ y) (hφ y) u (n ^ 2)
  set L : Fin n → ℝ := fun k => ∑ y, c k y * if u < φ y (t' k) then 1 else 0 with hL
  -- the parameters of the test
  set p : Fin n → NbhPar n := fun k => (⟨a k, by have := ha1 k; omega⟩, ⟨min (r k) (n ^ 2 + 1), by omega⟩,
    ⟨t k, by have := ht k; omega⟩, ⟨t' k, by have := ht' k; omega⟩, decide (L k ≤ 0)) with hp
  have hF : ∀ s, nbhTest p P s = nbhSym (nbhG a (fun k => min (r k) (n ^ 2 + 1)) t t'
      (fun k => if decide (L k ≤ 0) then 1 else -1) s) := fun s => rfl
  have hV := nbhG_vsum (T := T) (P := P) (fun k => nbh_sign (decide (L k ≤ 0))) hF
  have hcal := h₁ n hn1 P T hB (nbhTest p) ((nbhRepFam n).w p) ((nbhRepFam n).w_pos p)
    (fun s e => (nbhRepFam n).bdd p P s e)
    (by
      change Real.log (1 / (1 / (Fintype.card (Fin n → NbhPar n) : ℝ))) ≤ _
      rw [one_div_one_div]
      exact nbh_card_log hn2) T le_rfl
    (hV.trans (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith)) (hC p T le_rfl)
  have h := nbhG_cal hB.legal ht hF hcal
  have e2 : ∀ k, (if decide (L k ≤ 0) then (1 : ℝ) else -1) *
      ∑ y, (if a y ≤ t' k ∧ t' k < min (r y) (n ^ 2 + 1) then
        Dt K P (t k) k y - (n : ℝ) / K.q n * (if y ∈ Nt P (t k) k then 1 else 0) else 0) = n * |L k| := by
    intro k
    have e3 : ∑ y, (if a y ≤ t' k ∧ t' k < min (r y) (n ^ 2 + 1) then
        Dt K P (t k) k y - (n : ℝ) / K.q n * (if y ∈ Nt P (t k) k then 1 else 0) else 0) = -(n * L k) := by
      simp only [hL, hc, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      have h3 : t' k ≤ n ^ 2 := (ht' k).trans hT
      have h4 := ha2 y (t' k) h3
      have h5 : t' k < min (r y) (n ^ 2 + 1) ↔ t' k < r y := by rw [lt_min_iff]; omega
      simp only [h5, ← h4]
      by_cases h6 : u < φ y (t' k) <;> by_cases h7 : t' k < r y <;> simp only [h6, h7, and_true, and_false,
        ite_true, ite_false, mul_one, mul_zero, neg_zero]
      field_simp
      ring
    rw [e3]
    by_cases h3 : L k ≤ 0
    · simp only [h3, decide_true, ite_true, abs_of_nonpos]
      ring
    · simp only [h3, decide_false, Bool.false_eq_true, ite_false, abs_of_pos (not_le.1 h3)]
      ring
  rw [sum_congr rfl fun k _ => e2 k, ← mul_sum, abs_of_nonneg (by positivity)] at h
  have h9 : n * ∑ k, |L k| ≤ n * (ε * n) := h.trans (le_of_eq (by ring))
  exact le_of_mul_le_mul_left h9 hn0

end TriangleGame
