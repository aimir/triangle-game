module

public import TriangleGame.Lead.Force

/-!
# Counting pairs

`cross E P Q` is the number of ordered pairs in `P × Q` whose pair is in `E`, and `deg E v` is the number of pairs of `E` at `v`.
-/

@[expose] public section

open Finset Erdos778

namespace TriangleGame.Lead

variable {n q : ℕ}

/-- The number of `(a, b) ∈ P × Q` with `s(a, b) ∈ E`. -/
def cross (E : Finset (Sym2 (Fin n))) (P Q : Finset (Fin n)) : ℕ :=
  ((P ×ˢ Q).filter fun x => s(x.1, x.2) ∈ E).card

/-- The number of pairs of `E` at `v`. -/
def deg (E : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ := (univ.filter fun w => s(v, w) ∈ E).card

section Cross

variable {E E' S : Finset (Sym2 (Fin n))} {P P' Q Q' : Finset (Fin n)}

theorem cross_mono (hE : E ⊆ E') (hP : P ⊆ P') (hQ : Q ⊆ Q') : cross E P Q ≤ cross E' P' Q' := by
  refine card_le_card fun x hx => ?_
  simp only [mem_filter, mem_product] at hx ⊢
  exact ⟨⟨hP hx.1.1, hQ hx.1.2⟩, hE hx.2⟩

theorem cross_union_le : cross (E ∪ S) P Q ≤ cross E P Q + cross S P Q := by
  refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_product, mem_union] at hx ⊢
  tauto

/-- Each pair has two orders. -/
theorem cross_le_two_mul (h : ∀ a ∈ P, ∀ b ∈ Q, s(a, b) ∈ E → s(a, b) ∈ S) : cross E P Q ≤ 2 * S.card := by
  have h1 : ((P ×ˢ Q).filter fun x => s(x.1, x.2) ∈ E) ⊆ S.biUnion fun e => univ.filter fun x => s(x.1, x.2) = e := by
    intro x hx
    simp only [mem_filter, mem_product] at hx
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨_, h _ hx.1.1 _ hx.1.2 hx.2, rfl⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ 2 fun e _ => ?_).trans_eq (mul_comm _ _))
  induction e using Sym2.ind with
  | _ a b =>
    refine (card_le_card (t := {(a, b), (b, a)}) fun x hx => ?_).trans card_le_two
    simp only [mem_filter, mem_univ, true_and, Sym2.eq_iff] at hx
    simp only [mem_insert, mem_singleton, Prod.ext_iff]
    exact hx

theorem cross_eq_sum : cross E P Q = ∑ a ∈ P, (Q.filter fun b => s(a, b) ∈ E).card := by
  rw [cross, card_filter, sum_product]
  exact sum_congr rfl fun a _ => (card_filter _ _).symm

theorem sum_deg : ∑ v ∈ P, deg E v = cross E P univ := cross_eq_sum.symm

theorem cross_comm : cross E P Q = cross E Q P := by
  refine card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, by rw [Sym2.eq_swap]; exact hx.2⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · rintro ⟨a, b⟩ hx
    simp only [mem_filter, mem_product] at hx
    refine ⟨(b, a), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨hx.1.2, hx.1.1⟩, by rw [Sym2.eq_swap]; exact hx.2⟩

theorem cross_insert_le {y : Fin n} : cross E P (insert y Q) ≤ cross E P Q + (P.filter fun r => s(y, r) ∈ E).card := by
  rw [cross_comm, cross_comm (Q := Q), cross_eq_sum, cross_eq_sum]
  by_cases hy : y ∈ Q
  · rw [insert_eq_of_mem hy]; omega
  · rw [sum_insert hy, add_comm]

end Cross

section Deg

variable {E E' : Finset (Sym2 (Fin n))} {v : Fin n}

theorem deg_mono (h : E ⊆ E') : deg E v ≤ deg E' v :=
  card_le_card fun w hw => by simp only [mem_filter] at hw ⊢; exact ⟨hw.1, h hw.2⟩

theorem deg_eq_add (h : E ⊆ E') : deg E' v = deg E v + deg (E' \ E) v := by
  rw [deg, deg, deg, ← card_union_of_disjoint]
  · congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    have := @h s(v, w)
    tauto
  · rw [disjoint_left]
    intro w hw hw'
    simp only [mem_filter, mem_univ, true_and, mem_sdiff] at hw hw'
    exact hw'.2 hw

theorem sum_deg_le (V : Finset (Fin n)) : ∑ v ∈ V, deg E v ≤ 2 * E.card := by
  rw [sum_deg]
  exact cross_le_two_mul fun _ _ _ _ h => h

/-- A pair with one end in `V` is counted once, and there are few pairs with two ends in `V`. -/
theorem sum_deg_le_card_add (V : Finset (Fin n)) : ∑ v ∈ V, deg E v ≤ E.card + V.card ^ 2 := by
  have h1 : ((V ×ˢ (univ : Finset (Fin n))).filter fun x => s(x.1, x.2) ∈ E) ⊆
      ((V ×ˢ (univ \ V)).filter fun x => s(x.1, x.2) ∈ E) ∪ V ×ˢ V := by
    intro x hx
    simp only [mem_filter, mem_product, mem_union, mem_sdiff, mem_univ, true_and, and_true] at hx ⊢
    tauto
  rw [sum_deg]
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_le_card_of_injOn (fun x => s(x.1, x.2)) (fun x hx => ?_) ?_
    · simp only [coe_filter, Set.mem_ofPred_eq] at hx
      exact hx.2
    · rintro ⟨a, b⟩ hx ⟨c, d⟩ hy h
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_sdiff, mem_univ, true_and] at hx hy
      simp only [Sym2.eq_iff] at h
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h
      · rw [h1, h2]
      · exact absurd (h1 ▸ hx.1.1) hy.1.2
  · rw [card_product, sq]

theorem deg_insert_of_notMem {a b : Fin n} (ha : v ≠ a) (hb : v ≠ b) : deg (insert s(a, b) E) v = deg E v := by
  unfold deg
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert, Sym2.eq_iff]
  tauto

theorem deg_insert_left {a b : Fin n} (h : s(a, b) ∉ E) : deg (insert s(a, b) E) a = deg E a + 1 := by
  have h1 : (univ.filter fun w => s(a, w) ∈ insert s(a, b) E) = insert b (univ.filter fun w => s(a, w) ∈ E) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, Sym2.congr_right]
  rw [deg, h1, card_insert_of_notMem (by simpa using h), deg]

theorem deg_insert_right {a b : Fin n} (h : s(a, b) ∉ E) : deg (insert s(a, b) E) b = deg E b + 1 := by
  rw [Sym2.eq_swap] at h ⊢
  exact deg_insert_left h

/-- The number of the vertices with a large value. -/
theorem card_filter_lt_mul_le (V : Finset (Fin n)) (f : Fin n → ℕ) (t : ℝ) :
    ((V.filter fun v => t < f v).card : ℝ) * t ≤ ∑ v ∈ V, (f v : ℝ) := by
  calc ((V.filter fun v => t < f v).card : ℝ) * t = ∑ v ∈ V.filter fun v => t < f v, t := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ V.filter fun v => t < f v, (f v : ℝ) := sum_le_sum fun v hv => (mem_filter.1 hv).2.le
    _ ≤ ∑ v ∈ V, (f v : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

end Deg

end TriangleGame.Lead
