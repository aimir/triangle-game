module

public import TriangleGame.Board.LastRep

/-!
# Lemma 6(c) (`l:last`): the pairs closed by plays at `x`
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T t s0 : ℕ} {x : Fin n}

/-- The test `F⁴`. -/
noncomputable def lastF4 (K : Cst) (Z : Str) (s0 : ℕ) (x : Fin n) (J : Fin Z.M) (i : ℕ) (P : Course (Pr n)) (t : ℕ)
    (k : Fin n) : ℝ :=
  if cl K Z.R P t x = i then lastG K P s0 t x (fun y => if y ∈ clsSet K Z P s0 J then 1 else 0) k else 0

theorem last_ind01 (A : Finset (Fin n)) (y : Fin n) : (0 : ℝ) ≤ (if y ∈ A then 1 else 0) ∧
    (if y ∈ A then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num

theorem lastF4_abs_le (J : Fin Z.M) (i : ℕ) (P : Course (Pr n)) (t : ℕ) (k : Fin n) :
    |lastF4 K Z s0 x J i P t k| ≤ 1 := by
  unfold lastF4
  split_ifs
  · exact lastG_abs_le K P s0 t x (fun y => (last_ind01 _ y).1) k
  · simp

theorem lastF4_congr {J : Fin Z.M} {i : ℕ} (P P' : Course (Pr n)) (t : ℕ) (hs : s0 ≤ t) (h : ∀ s < t, P s = P' s) :
    lastF4 K Z s0 x J i P t = lastF4 K Z s0 x J i P' t := by
  funext k
  rw [lastF4, lastF4, last_clsSet_congr K Z fun s h' => h s (h'.trans_le hs), last_cl_congr K Z.R h,
    lastG_congr K hs h]

theorem lastF4_Vsum (hB : Basic K P T) (hn : 0 < n) (s0 : ℕ) (x : Fin n) (J : Fin Z.M) (i : ℕ) (ht : t ≤ T) :
    Vsum (Erdos778.boardEdges n) P (lastTest s0 x (lastF4 K Z s0 x J i)) t ≤
      3 + 1 / K.Λ * (Θn n / K.q n) * (n / elln n) := by
  have hq := last_q_pos K hn
  have hΛ := last_Λ_pos K
  have hΘ : 0 ≤ Θn n := pow_nonneg (Real.log_natCast_nonneg n) 5
  have := last_Vsum (s0 := s0) (x := x) hB (lastF4_abs_le (K := K) (s0 := s0) (x := x) J i P)
    (lastCell K Z.R P x i) (by positivity : 0 ≤ Θn n / (K.Λ * K.q n)) (fun s _ => lastCell_mono K Z.R P x i s)
    (fun s hs h0 k hk => by
      have h1 := last_ind_step True i (last_cl_mono K Z.R P s.le_succ x)
        (lastG_abs_le K P s0 s x (fun y => (last_ind01 (clsSet K Z P s0 J) y).1) k)
        (lastG_abs_le K P s0 (s + 1) x (fun y => (last_ind01 (clsSet K Z P s0 J) y).1) k)
      have h2 := lastG_step hB hn h0 hs hk (w' := fun y => if y ∈ clsSet K Z P s0 J then 1 else 0)
        (fun y => (last_ind01 (clsSet K Z P s0 J) y).1) (fun y => (last_ind01 (clsSet K Z P s0 J) y).2) (d := 0)
        (fun y => (sub_self _).ge) (fun y => (sub_self _).le)
      simp only [true_and] at h1
      unfold lastF4 lastCell
      linarith) ht
  have e : Θn n / (K.Λ * K.q n) * (n / elln n) = 1 / K.Λ * (Θn n / K.q n) * (n / elln n) := by
    field_simp
  linarith [lastCell_nonneg K Z.R P x i 0, lastCell_le K Z.R P x i t]

/-- Lemma 6(c) for one class and one cell. -/
theorem lastC (hB : Basic K P T) (hn : 9 ≤ n) {ε δ : ℝ} (hN : NbhOk K ε P T) (hs0 : s0 ≤ T) {J : Fin Z.M} {i : ℕ}
    (h : CalLe K P (lastTest s0 x (lastF4 K Z s0 x J i)) T (δ * n)) :
    (∑ t ∈ Ico s0 T, if cl K Z.R P t x = i then K.βn n / n * ∑ k, (if s(x, k) ∈ (P t).free then
      gs K P t * ∑ y ∈ Ot P t x ∩ clsSet K Z P s0 J, Dt K P s0 k y else 0) else 0) / n -
        K.βn n * (K.Λ * δ + K.C₀ * ε + 2 * K.Λ / Real.log n ^ 2) ≤
    (∑ t ∈ Ico s0 T, if cl K Z.R P t x = i then ((hitBy P t x ∩ clsSet K Z P s0 J).card : ℝ) else 0) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := last_threat hB hn hN hs0 le_rfl (A := (Ico s0 T).filter fun t => cl K Z.R P t x = i)
    (filter_subset _ _) (φ := fun y _ => if y ∈ clsSet K Z P s0 J then 1 else 0) (fun y => monotone_const)
    (fun y _ => last_ind01 _ y) (fun s hs k => by simp only [lastF4, mem_filter, hs, true_and]) h
  rw [sub_le_iff_le_add, div_add' _ _ _ hn'.ne']
  refine div_le_div_of_nonneg_right ?_ hn'.le
  refine le_trans (le_of_eq ?_) (h1.trans (add_le_add_left ?_ _))
  · rw [sum_filter, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    split_ifs
    · congr 1
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      split_ifs
      · congr 1
        rw [← filter_mem_eq_inter, sum_filter]
        exact sum_congr rfl fun y _ => by split_ifs <;> simp
      · simp
    · simp
  · rw [sum_filter]
    refine sum_le_sum fun s _ => ?_
    split_ifs
    · by_cases hx : x ∈ (P s).m
      · obtain ⟨k, hk⟩ := Sym2.mem_iff_exists.1 hx
        have := lastRow_mk x (fun k => ∑ y ∈ Nt P s k ∩ Ot P s x, if y ∈ clsSet K Z P s0 J then (1 : ℝ) else 0) k
        rw [lastRow, ← hk] at this
        rw [this, sum_boole, filter_mem_eq_inter]
        refine Nat.cast_le.2 (card_le_card (inter_subset_inter_right fun y hy => ?_))
        exact mem_filter.2 ⟨mem_univ y, k, hk, hy⟩
      · have := lastRow_zero (fun k => ∑ y ∈ Nt P s k ∩ Ot P s x, if y ∈ clsSet K Z P s0 J then (1 : ℝ) else 0) hx
        rw [lastRow] at this
        rw [this]
        exact Nat.cast_nonneg _
    · exact le_rfl

end TriangleGame
