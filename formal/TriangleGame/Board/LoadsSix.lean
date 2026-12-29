module

public import TriangleGame.Board.Core
public import TriangleGame.Board.LoadsNum

/-!
# Loads: the cost of step (6)

The first part of the proof of Lemma 11 (`B:load`) of the text: how many pairs are claimed in step (6) of one turn if
the loads are small.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

theorem loads_mem_Nb {A : Finset (Pr n)} {x y : Fin n} : y ∈ Nb A x ↔ s(x, y) ∈ A := by simp [Nb]

theorem loads_Nb_card_le (A : Finset (Pr n)) (x : Fin n) : (Nb A x).card ≤ A.card :=
  card_le_card_of_injOn (fun y => s(x, y)) (fun _ hy => loads_mem_Nb.1 hy)
    fun _ _ _ _ h => Sym2.congr_right.1 h

/-- Every pair has at most two ends. -/
theorem loads_sum_Nb (A : Finset (Pr n)) : ∑ x, (Nb A x).card ≤ 2 * A.card := by
  rw [← card_sigma]
  refine card_le_mul_card_image_of_maps_to (f := fun p : (_ : Fin n) × Fin n => s(p.1, p.2)) (fun p hp => ?_) 2 ?_
  · exact loads_mem_Nb.1 (mem_sigma.1 hp).2
  · intro e _
    induction e with
    | _ u v =>
      refine (card_le_card (t := {⟨u, v⟩, ⟨v, u⟩}) fun p hp => ?_).trans card_le_two
      obtain ⟨a, b⟩ := p
      rcases Sym2.eq_iff.1 (mem_filter.1 hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

theorem loads_redAt_succ (P : Course (Pr n)) (t : ℕ) : redAt P (t + 1) = insert (P t).m (redAt P t) := by
  simp [redAt, range_add_one, image_insert]

theorem loads_mem_op_succ {P : Course (Pr n)} {t : ℕ} {e : Pr n} :
    e ∈ op P (t + 1) ↔ e ∈ op P t ∧ e ∉ insert (P t).m (P t).cl := by
  simp only [op, opn, closedAt, range_add_one, biUnion_insert, mem_sdiff, mem_union, not_or]
  tauto

theorem loads_Nt_mono (P : Course (Pr n)) (t : ℕ) (k : Fin n) : Nt P t k ⊆ Nt P (t + 1) k := fun y hy => by
  rw [Nt, loads_mem_Nb] at *
  rw [loads_redAt_succ]
  exact mem_insert_of_mem hy

/-- In one turn a vertex gets at most one new Maker neighbour. -/
theorem loads_Nt_new (P : Course (Pr n)) (t : ℕ) (k : Fin n) : (Nt P (t + 1) k \ Nt P t k).card ≤ 1 := by
  refine (card_le_card (t := Nb {(P t).m} k) fun y hy => ?_).trans (loads_Nb_card_le _ _)
  rw [mem_sdiff, Nt, Nt, loads_mem_Nb, loads_mem_Nb, loads_redAt_succ, mem_insert] at hy
  rw [loads_mem_Nb, mem_singleton]
  tauto

variable {K : Cst} {P : Course (Pr n)} {T t : ℕ}

/-- The cost of one service: at most `2 |L| / ln³ n` vertices have `Θ` Maker neighbours in a load `L`. -/
theorem loads_cost (hb : LoadsBig K n) (h : Basic0 K P T) (ht : t ≤ T) (W L : Finset (Fin n))
    (hW : ∀ k ∈ W, Θn n ≤ ((Nt P (t + 1) k ∩ L).card : ℝ)) (hL : (L.card : ℝ) ≤ 6 * K.q n) :
    Real.log n ^ 3 * W.card ≤ 2 * L.card := by
  have hl := hb.log_ge
  have hq : (0 : ℝ) < K.q n := by
    have h1 : (0 : ℝ) < elln n := lt_of_lt_of_le (by positivity) hb.ell_ge
    exact lt_of_lt_of_le (by positivity) hb.q_ge
  have h1 : Θn n * W.card ≤ ∑ k ∈ W, ((Nt P (t + 1) k ∩ L).card : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hW
  have h2 : ∑ k ∈ W, ((Nt P (t + 1) k ∩ L).card : ℝ) ≤ ∑ k ∈ W, (((Nt P t k ∩ L).card : ℝ) + 1) := by
    refine sum_le_sum fun k _ => ?_
    have h3 : Nt P (t + 1) k ∩ L ⊆ (Nt P t k ∩ L) ∪ (Nt P (t + 1) k \ Nt P t k) := by
      intro y hy
      simp only [mem_union, mem_inter, mem_sdiff] at *
      tauto
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    have h5 := loads_Nt_new P t k
    exact_mod_cast h4.trans (Nat.add_le_add_left h5 _)
  have h3 : ∑ k ∈ W, ((Nt P t k ∩ L).card : ℝ) =
      (((W ×ˢ L).filter fun p => s(p.1, p.2) ∈ redAt P t).card : ℝ) := by
    rw [card_filter, sum_product]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
    push_cast
    exact sum_congr rfl fun y _ => by simp only [Nt, loads_mem_Nb]
  have h4 := h.edges t ht W L
  rw [sum_add_distrib, h3, sum_const, nsmul_eq_mul, mul_one] at h2
  have h5 : 2 / (K.η * K.q n) * W.card * L.card ≤ 12 / K.η * W.card := by
    have hη := K.η_pos
    calc 2 / (K.η * K.q n) * W.card * L.card ≤ 2 / (K.η * K.q n) * W.card * (6 * K.q n) := by gcongr
      _ = 12 / K.η * W.card := by field_simp; ring
  have h6 := mul_le_mul_of_nonneg_right hb.log_η (Nat.cast_nonneg (α := ℝ) W.card)
  have h7 : Real.log n ^ 5 * W.card ≤ 2 * (Real.log n ^ 2 * L.card) := by
    unfold Θn at h1
    nlinarith
  have h8 : 0 < Real.log n ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h8
  linarith

theorem loads_Γ_nonneg (K : Cst) (n : ℕ) : 0 ≤ K.Γ n := by
  have := Real.log_natCast_nonneg n
  have := K.ρ_pos
  unfold Cst.Γ
  positivity

theorem loads_mem_six {e : Pr n} : e ∈ six K P t ↔ ∃ x ∈ served K P t, ∃ k,
    s(x, k) ∈ op P t \ insert (P t).m (P t).pre ∧ Θn n ≤ ((Nt P (t + 1) k ∩ loadMidAt K P t x).card : ℝ) ∧
      s(x, k) = e := by
  simp only [six, sixClaims, mem_biUnion, mem_image, mem_filter, loads_mem_Nb, Nt, and_assoc]

/-- Step (6) of turn `t` closes at most `ρ q / 8` pairs, and at most `q / ln² n` at every vertex, if the loads are at
most `6 q`. -/
theorem loads_six (hb : LoadsBig K n) (h : Basic0 K P T) (ht : t ≤ T)
    (hs : ServeOk n (fun x => (loadMidAt K P t x).card) (elln n) (K.Γ n) (served K P t))
    (hL : ∀ x, ((loadMidAt K P t x).card : ℝ) ≤ 6 * K.q n) :
    ((six K P t).card : ℝ) ≤ K.ρ * K.q n / 8 ∧
      ∀ x, ((Nb (six K P t) x).card : ℝ) ≤ K.q n / Real.log n ^ 2 := by
  have hl := hb.log_ge
  have hl3 : 0 < Real.log n ^ 3 := by positivity
  have hell : (0 : ℝ) < elln n := lt_of_lt_of_le (by positivity) hb.ell_ge
  have hq : (0 : ℝ) < K.q n := lt_of_lt_of_le (by positivity) hb.q_ge
  have hρ := K.ρ_pos
  set W : Fin n → Finset (Fin n) := fun x => (Nb (op P t \ insert (P t).m (P t).pre) x).filter fun k =>
    Θn n ≤ ((Nt P (t + 1) k ∩ loadMidAt K P t x).card : ℝ) with hW
  have hWc : ∀ x, Real.log n ^ 3 * (W x).card ≤ 2 * (loadMidAt K P t x).card := fun x =>
    loads_cost hb h ht _ _ (fun k hk => (mem_filter.1 hk).2) (hL x)
  constructor
  · have h1 : ((six K P t).card : ℝ) ≤ ∑ x ∈ served K P t, ((W x).card : ℝ) := by
      have : (six K P t).card ≤ ∑ x ∈ served K P t, (W x).card :=
        card_biUnion_le.trans (sum_le_sum fun x _ => card_image_le)
      exact_mod_cast this
    have h2 : Real.log n ^ 3 * ∑ x ∈ served K P t, ((W x).card : ℝ) ≤ 2 * K.Γ n := by
      rw [mul_sum]
      refine (sum_le_sum fun x _ => hWc x).trans ?_
      rw [← mul_sum]
      linarith [hs.sum_le]
    refine h1.trans (le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) hl3)
    unfold Cst.Γ
    ring
  · intro x
    have h1 : Nb (six K P t) x ⊆ W x ∪ served K P t := by
      intro y hy
      rw [loads_mem_Nb, loads_mem_six] at hy
      obtain ⟨x', hx', k, hk, hΘ, he⟩ := hy
      rw [mem_union]
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (mem_filter.2 ⟨loads_mem_Nb.2 hk, hΘ⟩)
      · exact Or.inr hx'
    have h2 : ((Nb (six K P t) x).card : ℝ) ≤ (W x).card + (served K P t).card := by
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    have h3 : (elln n : ℝ) * (served K P t).card ≤ K.Γ n := by
      refine le_trans ?_ hs.sum_le
      rw [mul_comm, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun x hx => by exact_mod_cast hs.ge x hx
    -- both numbers are at most `q / (2 ln² n)`
    set L := Real.log n with hLdef
    have hl2 : 0 < L ^ 2 := by positivity
    have h4 : L ^ 2 * (W x).card ≤ K.q n / 2 := by
      have h5 := (hWc x).trans (mul_le_mul_of_nonneg_left (hL x) zero_le_two)
      have h6 : 24 * (L ^ 2 * (W x).card) ≤ L ^ 3 * (W x).card := by
        have : 24 * (L ^ 2 * (W x).card) ≤ L * (L ^ 2 * (W x).card) :=
          mul_le_mul_of_nonneg_right hl (by positivity)
        linarith
      linarith
    have h5 : L ^ 2 * (served K P t).card ≤ K.q n / 2 := by
      refine le_of_mul_le_mul_left ?_ hell
      calc (elln n : ℝ) * (L ^ 2 * (served K P t).card) = L ^ 2 * (elln n * (served K P t).card) := by ring
        _ ≤ L ^ 2 * K.Γ n := by gcongr
        _ = K.ρ * (L ^ 5 * (K.q n / 16)) := by unfold Cst.Γ; ring
        _ ≤ 1 * (L ^ 6 * (K.q n / 16)) := by
          have := K.ρ_lt.le
          have : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
          gcongr
        _ ≤ 1 * (elln n * (K.q n / 16)) := by
          have := hb.ell_ge
          gcongr
        _ ≤ elln n * (K.q n / 2) := by nlinarith [mul_pos hell hq]
    rw [le_div_iff₀ hl2]
    nlinarith

end TriangleGame
