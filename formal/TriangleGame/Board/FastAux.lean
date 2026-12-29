module

public import TriangleGame.Board.Flags

/-!
# Simple facts about open pairs, checkpoints and numbers of plays
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-! ### Open pairs -/

theorem fast_op_anti (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) : op P t ⊆ op P s :=
  Calibration.opn_anti _ P h

theorem fast_mem_Ot {P : Course (Pr n)} {t : ℕ} {x y : Fin n} : y ∈ Ot P t x ↔ s(x, y) ∈ op P t := by
  simp [Ot, Nb]

theorem fast_Ot_anti (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) (x : Fin n) : Ot P t x ⊆ Ot P s x :=
  fun _ hy => fast_mem_Ot.2 (fast_op_anti P h (fast_mem_Ot.1 hy))

/-- A pair claimed in the steps (1)-(5) of turn `s` is closed later. -/
theorem fast_not_op {K : Cst} {P : Course (Pr n)} {s t : ℕ} (h : TurnOk K P s) (hst : s < t) {e : Pr n}
    (he : e ∈ (P s).pre) : e ∉ op P t := by
  intro ho
  refine (mem_sdiff.1 ho).2 (mem_biUnion.2 ⟨s, mem_range.2 hst, mem_insert_of_mem ?_⟩)
  rw [h.cl_eq]
  exact mem_union_left _ he

theorem fast_pre_disjoint {K : Cst} {P : Course (Pr n)} {T : ℕ} (h : ∀ t < T, TurnOk K P t) {s t : ℕ}
    (hs : s < T) (ht : t < T) (hne : s ≠ t) : Disjoint (P s).pre (P t).pre := by
  have key : ∀ s t, s < T → t < T → s < t → Disjoint (P s).pre (P t).pre := by
    intro s t hs ht hst
    exact disjoint_left.2 fun e h1 h2 =>
      fast_not_op (h s hs) hst h1 (mem_of_mem_erase ((h t ht).pre_sub h2))
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key s t hs ht h1
  · exact (key t s ht hs h1).symm

/-! ### The number `q` and the checkpoints -/

theorem fast_q_sq (K : Cst) (n : ℕ) : 2 * (n : ℝ) ≤ (K.q n : ℝ) ^ 2 := by
  have hβ := K.β_gt
  have h0 : (0 : ℝ) ≤ K.β * n := by positivity
  have h1 : √(K.β * n) ≤ K.q n := Nat.le_ceil _
  calc 2 * (n : ℝ) ≤ K.β * n := by gcongr
    _ = √(K.β * n) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ _ := by gcongr

theorem fast_q_large (K : Cst) (C : ℝ) : ∃ N₀ : ℕ, ∀ n ≥ N₀, C ≤ K.q n := by
  refine ⟨⌈C ^ 2⌉₊, fun n hn => ?_⟩
  have h1 : C ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 := fast_q_sq K n
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact le_of_sq_le_sq (by linarith) (Nat.cast_nonneg _)

theorem fast_ck_mono (Z : Str) (K : Cst) (n : ℕ) {v w : ℕ} (h : v ≤ w) : Z.ck K n v ≤ Z.ck K n w := by
  have := Z.ν_pos
  unfold Str.ck
  gcongr

theorem fast_ck_zero (Z : Str) (K : Cst) (n : ℕ) : Z.ck K n 0 = 0 := by simp [Str.ck]

/-- Two windows have at most `2 ν n q + 1` turns. -/
theorem fast_ck_two (Z : Str) (K : Cst) (n w : ℕ) :
    (Z.ck K n (w + 2) : ℝ) ≤ Z.ck K n w + 2 * Z.ν * n * K.q n + 1 := by
  have hν := Z.ν_pos
  have h1 : (Z.ck K n (w + 2) : ℝ) < ((w + 2 : ℕ) : ℝ) * Z.ν * n * K.q n + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (w : ℝ) * Z.ν * n * K.q n ≤ Z.ck K n w := Nat.le_ceil _
  push_cast at h1
  linarith

/-- A window has at least `ν n q - 1` turns. -/
theorem fast_ck_one (Z : Str) (K : Cst) (n w : ℕ) :
    (Z.ck K n w : ℝ) + Z.ν * n * K.q n - 1 ≤ Z.ck K n (w + 1) := by
  have hν := Z.ν_pos
  have h1 : (Z.ck K n w : ℝ) < (w : ℝ) * Z.ν * n * K.q n + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : ((w + 1 : ℕ) : ℝ) * Z.ν * n * K.q n ≤ Z.ck K n (w + 1) := Nat.le_ceil _
  push_cast at h2
  linarith

/-! ### Numbers of plays -/

theorem fast_plays_add (P : Course (Pr n)) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (v : Fin n) :
    plays P a b v + plays P b c v = plays P a c v := by
  simp only [plays, card_filter]
  exact sum_Ico_consecutive _ h1 h2

theorem fast_plays_mono (P : Course (Pr n)) {a b c : ℕ} (h : b ≤ c) (v : Fin n) :
    plays P a b v ≤ plays P a c v := by
  unfold plays
  gcongr

theorem fast_plays_succ_le (P : Course (Pr n)) (a t : ℕ) (v : Fin n) :
    plays P a (t + 1) v ≤ plays P a t v + 1 := by
  unfold plays
  calc _ ≤ (insert t ((Ico a t).filter fun s => v ∈ (P s).m)).card := by
        refine card_le_card fun s hs => ?_
        simp only [mem_filter, mem_Ico, mem_insert] at hs ⊢
        rcases hs with ⟨⟨h1, h2⟩, h3⟩
        by_cases h : s = t
        · exact Or.inl h
        · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
    _ ≤ _ := card_insert_le _ _

theorem fast_sum_plays (P : Course (Pr n)) (a b : ℕ) : ∑ v, plays P a b v ≤ 2 * (b - a) := by
  simp only [plays, card_filter]
  rw [sum_comm]
  calc ∑ s ∈ Ico a b, ∑ v : Fin n, (if v ∈ (P s).m then 1 else 0) ≤ ∑ _s ∈ Ico a b, 2 := by
        refine sum_le_sum fun s _ => ?_
        rw [← card_filter]
        induction (P s).m using Sym2.inductionOn with
        | _ x y =>
          refine (card_le_card (t := {x, y}) fun v hv => ?_).trans card_le_two
          simpa using hv
    _ = _ := by simp [mul_comm]

/-- At most `c` plays at `v` come before the number of plays reaches `c`. -/
theorem fast_low (P : Course (Pr n)) (a b : ℕ) (v : Fin n) {c : ℝ} (hc : 0 ≤ c) :
    (((Ico a b).filter fun t => v ∈ (P t).m ∧ (plays P a (t + 1) v : ℝ) < c).card : ℝ) ≤ c := by
  set S := (Ico a b).filter fun t => v ∈ (P t).m ∧ (plays P a (t + 1) v : ℝ) < c with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simpa using hc
  · have h1 := S.max'_mem h
    have h2 : S.card ≤ plays P a (S.max' h + 1) v := by
      refine card_le_card fun s hs => ?_
      have h3 := S.le_max' s hs
      have h4 := mem_filter.1 hs
      exact mem_filter.2 ⟨mem_Ico.2 ⟨(mem_Ico.1 h4.1).1, by omega⟩, h4.2.1⟩
    have h4 := (mem_filter.1 h1).2.2
    calc (S.card : ℝ) ≤ plays P a (S.max' h + 1) v := by exact_mod_cast h2
      _ ≤ c := h4.le

end TriangleGame
