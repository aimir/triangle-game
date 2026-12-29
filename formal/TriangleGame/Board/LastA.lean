module

public import TriangleGame.Board.LastNum

/-!
# Lemma 6(a) (`l:last`): the new Maker neighbours of `x`
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T t s0 : ℕ} {x : Fin n}

/-- The test `F¹`: whether `ky` was open at time `s0`. -/
noncomputable def lastF1 (s0 : ℕ) (y : Fin n) (P : Course (Pr n)) (_t : ℕ) (k : Fin n) : ℝ :=
  if k ∈ Ot P s0 y then 1 else 0

theorem lastF1_abs_le (s0 : ℕ) (y : Fin n) (P : Course (Pr n)) (t : ℕ) (k : Fin n) : |lastF1 s0 y P t k| ≤ 1 := by
  unfold lastF1; split_ifs <;> simp

theorem lastF1_congr {s0 : ℕ} {y : Fin n} (P P' : Course (Pr n)) (t : ℕ) (hs : s0 ≤ t) (h : ∀ s < t, P s = P' s) :
    lastF1 s0 y P t = lastF1 s0 y P' t := by
  funext k
  rw [lastF1, lastF1, last_Ot_congr fun s h' => h s (h'.trans_le hs)]

theorem lastF1_Vsum (hB : Basic K P T) (s0 : ℕ) (x y : Fin n) (ht : t ≤ T) :
    Vsum (Erdos778.boardEdges n) P (lastTest s0 x (lastF1 s0 y)) t ≤ 1 := by
  have := last_Vsum (s0 := s0) (x := x) hB (lastF1_abs_le s0 y P) (fun _ => 0) le_rfl (fun _ _ => le_rfl)
    (fun s _ _ k _ => by simp [lastF1]) ht
  simpa using this

/-- Lemma 6(a) for one vertex `y` and one time `t`. -/
theorem lastA (hn : 0 < n) {y : Fin n} {δ : ℝ} (hs : s0 ≤ t)
    (h : CalLe K P (lastTest s0 x (lastF1 s0 y)) t (δ * n)) :
    (((Nt P t x \ Nt P s0 x) ∩ Ot P s0 y).card : ℝ) / K.q n ≤
      (∑ k ∈ Ot P s0 y, (Dt K P t x k - Dt K P s0 x k)) / n + δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq := last_q_pos K hn
  have h2 := (abs_le.1 (last_c2 h)).1
  rw [sum_sub_distrib, ← mul_sum] at h2
  have hM : (((Nt P t x \ Nt P s0 x) ∩ Ot P s0 y).card : ℝ) ≤
      ∑ s ∈ Ico s0 t, ∑ k, if (P s).m = s(x, k) then lastF1 s0 y P s k else 0 := by
    rw [sum_comm]
    have : (((Nt P t x \ Nt P s0 x) ∩ Ot P s0 y).card : ℝ) =
        ∑ k, if k ∈ (Nt P t x \ Nt P s0 x) ∩ Ot P s0 y then (1 : ℝ) else 0 := by
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
    rw [this]
    refine sum_le_sum fun k _ => ?_
    have h0 : ∀ s ∈ Ico s0 t, 0 ≤ if (P s).m = s(x, k) then lastF1 s0 y P s k else 0 := fun s _ => by
      unfold lastF1; split_ifs <;> norm_num
    split_ifs with hk
    · simp only [mem_inter, mem_sdiff] at hk
      obtain ⟨⟨h1, h3⟩, h4⟩ := hk
      obtain ⟨s, hst, e⟩ := last_mem_Nt.1 h1
      have h5 : s0 ≤ s := by
        by_contra h5
        exact h3 (last_mem_Nt.2 ⟨s, not_le.1 h5, e⟩)
      refine le_trans ?_ (single_le_sum h0 (mem_Ico.2 ⟨h5, hst⟩))
      rw [ite_eq_left e, lastF1, ite_eq_left h4]
    · exact sum_nonneg h0
  have hG : ∑ s ∈ Ico s0 t, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then lastF1 s0 y P s k else 0) =
      ∑ k ∈ Ot P s0 y, (Dt K P t x k - Dt K P s0 x k) := by
    simp only [last_Dt_sub K P hs, mul_sum]
    rw [sum_comm, ← sum_filter_add_sum_filter_not univ (· ∈ Ot P s0 y), filter_mem_eq_inter, univ_inter]
    rw [sum_eq_zero (s := {k ∈ univ | k ∉ Ot P s0 y}) fun k hk => sum_eq_zero fun s _ => by
      simp [lastF1, (mem_filter.1 hk).2], add_zero]
    refine sum_congr rfl fun k hk => sum_congr rfl fun s _ => ?_
    simp [lastF1, hk]
  rw [hG] at h2
  rw [div_add' _ _ _ hn'.ne', div_le_div_iff₀ hq hn']
  have h3 : (n : ℝ) / K.q n * (((Nt P t x \ Nt P s0 x) ∩ Ot P s0 y).card : ℝ) ≤
      ∑ k ∈ Ot P s0 y, (Dt K P t x k - Dt K P s0 x k) + δ * n := by
    have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ n / K.q n)
    linarith
  calc _ = (n : ℝ) / K.q n * (((Nt P t x \ Nt P s0 x) ∩ Ot P s0 y).card : ℝ) * K.q n := by field_simp
    _ ≤ _ := by gcongr

end TriangleGame
