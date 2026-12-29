module

public import TriangleGame.Play.Breaker
public import TriangleGame.Play.Statements

/-!
# The lower bound

Maker builds a star at a vertex `v`. As soon as a pair of leaves is open he takes it and has a triangle. If no
pair of leaves and no pair at `v` is open, Breaker owns at least `i(i-1)/2 + (n-1-i)` pairs after `i` turns, which
is more than `i q` if `q < √(2n-2) - 3/2`.
-/

@[expose] public section

open Finset Erdos778

namespace TriangleGame

variable {n q : ℕ}

theorem mk_mem_boardEdges {a b : Fin n} : s(a, b) ∈ boardEdges n ↔ a ≠ b := by
  simp [boardEdges]

/-- A position in which Maker already has a triangle is won for him. -/
theorem firstWins_of_triangle (fuel : ℕ) (b : Bool) (red blue : Finset (Sym2 (Fin n)))
    (h : ¬ (graphOf red).CliqueFree 3) :
    FirstWins n 1 q (fun red _ ↦ ¬ (graphOf red).CliqueFree 3) fuel b red blue := by
  induction fuel generalizing b red blue with
  | zero => exact h
  | succ k ih =>
    by_cases hfree : boardEdges n \ (red ∪ blue) = ∅
    · exact (firstWins_of_full hfree _ _).2 h
    cases b
    · rw [firstWins_breaker hfree]
      exact fun S _ _ => ih _ _ _ h
    · rw [firstWins_maker hfree]
      obtain ⟨S, hS, hc⟩ := exists_subset_card_eq
        (min_le_right 1 (boardEdges n \ (red ∪ blue)).card)
      refine ⟨S, hS, hc, ih _ _ _ fun hf => h (hf.anti ?_)⟩
      exact SimpleGraph.fromEdgeSet_mono (by simp)

/-- The star with centre `v` and set of leaves `L`. -/
def star (v : Fin n) (L : Finset (Fin n)) : Finset (Sym2 (Fin n)) := L.image fun w => s(v, w)

theorem star_insert (v w : Fin n) (L : Finset (Fin n)) : star v (insert w L) = star v L ∪ {s(v, w)} := by
  rw [star, image_insert, insert_eq, union_comm, star]

/-- A star and a pair of leaves contain a triangle. -/
theorem triangle_of_star {v a b : Fin n} {L : Finset (Fin n)} (hv : v ∉ L) (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) : ¬ (graphOf (star v L ∪ {s(a, b)})).CliqueFree 3 := by
  intro h
  refine h {v, a, b} (SimpleGraph.is3Clique_triple_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨mem_coe.2 (mem_union_left _ (mem_image_of_mem _ ha)), fun h => hv (h ▸ ha)⟩
  · rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨mem_coe.2 (mem_union_left _ (mem_image_of_mem _ hb)), fun h => hv (h ▸ hb)⟩
  · rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨by simp, hab⟩

/-- `i q < i(i-1)/2 + (n-1-i)`, multiplied by 2. -/
theorem star_count (hq : (2 * q + 3) ^ 2 < 8 * (n - 1)) (i : ℕ) :
    2 * (i * q) + 3 * i < i * i + 2 * (n - 1) := by
  zify at hq ⊢
  nlinarith [sq_nonneg (2 * (i : ℤ) - (2 * q + 3))]

/-- As long as Breaker has at most `i q` pairs, where `i` is the number of leaves of Maker's star, a pair of leaves
or a pair at the centre is open. -/
theorem exists_open (hn : 4 ≤ n) (hq : (2 * q + 3) ^ 2 < 8 * (n - 1)) {v : Fin n} {L : Finset (Fin n)}
    (hv : v ∉ L) {blue : Finset (Sym2 (Fin n))} (hb : blue.card ≤ L.card * q) :
    (∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ s(a, b) ∈ boardEdges n \ (star v L ∪ blue)) ∨
      ∃ w ∉ insert v L, s(v, w) ∈ boardEdges n \ (star v L ∪ blue) := by
  by_contra! hcon
  obtain ⟨h1, h2⟩ := hcon
  have hA : L.offDiag.image Sym2.mk.uncurry ⊆ blue := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 he
    obtain ⟨ha, hb, hne⟩ := mem_offDiag.1 hab
    have h := h1 a ha b hb hne
    simp only [mem_sdiff, mk_mem_boardEdges, mem_union, not_and, not_not] at h
    refine (h hne).resolve_left fun h3 => ?_
    obtain ⟨w, hw, h4⟩ := mem_image.1 h3
    rcases Sym2.eq_iff.1 h4 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hv ‹_›
  have hB : (univ \ insert v L).image (fun w => s(v, w)) ⊆ blue := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := mem_image.1 he
    have hw := (mem_sdiff.1 hw).2
    have h := h2 w hw
    have hne : v ≠ w := fun h => hw (h ▸ mem_insert_self _ _)
    simp only [mem_sdiff, mk_mem_boardEdges, mem_union, not_and, not_not] at h
    refine (h hne).resolve_left fun h3 => ?_
    obtain ⟨u, hu, h4⟩ := mem_image.1 h3
    rw [Sym2.congr_right] at h4
    exact hw (mem_insert_of_mem (h4 ▸ hu))
  have hdisj : Disjoint (L.offDiag.image Sym2.mk.uncurry) ((univ \ insert v L).image (fun w => s(v, w))) := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 he
    obtain ⟨ha, hb, hne⟩ := mem_offDiag.1 hab
    obtain ⟨w, hw, h4⟩ := mem_image.1 he'
    rcases Sym2.eq_iff.1 h4 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hv ‹_›
  have hc := card_le_card (union_subset hA hB)
  rw [card_union_of_disjoint hdisj, Sym2.card_image_offDiag,
    card_image_of_injective _ (fun a b h => Sym2.congr_right.1 h), card_sdiff_of_subset (subset_univ _),
    card_insert_of_notMem hv, card_univ, Fintype.card_fin] at hc
  have h3 := star_count hq L.card
  have h4 := Nat.choose_two_right L.card
  have h5 : L.card * (L.card - 1) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_pred_self _)
  have h6 : L.card * (L.card - 1) + L.card = L.card * L.card := by
    cases L.card <;> simp [Nat.mul_succ]
  have h7 : L.card + 1 ≤ n := by
    simpa [card_insert_of_notMem hv] using card_le_univ (insert v L)
  omega

/-- The induction: Maker is to move, his pairs form a star with set of leaves `L`, and Breaker has at most `q`
pairs for each leaf. The hypothesis `hf` says that enough turns are left; for `q = 0`, where Breaker passes, Maker
needs three turns of his own. -/
theorem firstWins_star (hn : 4 ≤ n) (hq : (2 * q + 3) ^ 2 < 8 * (n - 1)) {v : Fin n} (fuel : ℕ)
    (L : Finset (Fin n)) (blue : Finset (Sym2 (Fin n))) (hv : v ∉ L) (hb : blue.card ≤ L.card * q)
    (hf : (1 ≤ q ∧ (boardEdges n \ (star v L ∪ blue)).card ≤ fuel) ∨
      (q = 0 ∧ L.card ≤ 2 ∧ 5 ≤ fuel + 2 * L.card)) :
    FirstWins n 1 q (fun red _ ↦ ¬ (graphOf red).CliqueFree 3) fuel true (star v L) blue := by
  induction fuel using Nat.strong_induction_on generalizing L blue with
  | _ fuel ih =>
  have hopen := exists_open hn hq hv hb
  have hne : boardEdges n \ (star v L ∪ blue) ≠ ∅ := by
    rintro h
    rw [h] at hopen
    simp at hopen
  have h1 : 1 ≤ (boardEdges n \ (star v L ∪ blue)).card := card_pos.2 (nonempty_iff_ne_empty.2 hne)
  obtain _ | k := fuel
  · omega
  rw [firstWins_maker hne, min_eq_left h1]
  by_cases hleaf : ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ s(a, b) ∈ boardEdges n \ (star v L ∪ blue)
  · obtain ⟨a, ha, b, hb, hab, h⟩ := hleaf
    exact ⟨{s(a, b)}, singleton_subset_iff.2 h, card_singleton _,
      firstWins_of_triangle _ _ _ _ (triangle_of_star hv ha hb hab)⟩
  obtain ⟨w, hw, h⟩ := hopen.resolve_left hleaf
  refine ⟨{s(v, w)}, singleton_subset_iff.2 h, card_singleton _, ?_⟩
  rw [← star_insert]
  have hwL : w ∉ L := fun h => hw (mem_insert_of_mem h)
  have hv' : v ∉ insert w L := by
    rw [mem_insert, not_or]
    exact ⟨fun h => hw (h ▸ mem_insert_self _ _), hv⟩
  have hcard : (insert w L).card = L.card + 1 := card_insert_of_notMem hwL
  have hb' : blue.card ≤ (insert w L).card * q := by
    rw [hcard, add_mul]; omega
  -- One pair fewer is free.
  have hfree : boardEdges n \ (star v (insert w L) ∪ blue) = (boardEdges n \ (star v L ∪ blue)).erase s(v, w) := by
    ext x
    simp only [star_insert, mem_sdiff, mem_union, mem_singleton, mem_erase]
    tauto
  have hfc := card_erase_of_mem h
  rw [← hfree] at hfc
  have hopen' := exists_open hn hq hv' hb'
  have hne' : boardEdges n \ (star v (insert w L) ∪ blue) ≠ ∅ := by
    rintro h
    rw [h] at hopen'
    simp at hopen'
  have h1' : 1 ≤ (boardEdges n \ (star v (insert w L) ∪ blue)).card :=
    card_pos.2 (nonempty_iff_ne_empty.2 hne')
  -- For `q = 0` a pair of leaves is open as soon as there are two leaves.
  have hq0 : q = 0 → L.card ≤ 1 := by
    rintro rfl
    by_contra! hL
    obtain ⟨a, ha, b, hb2, hab⟩ := one_lt_card.1 hL
    have hblue : blue = ∅ := card_eq_zero.1 (by omega)
    refine hleaf ⟨a, ha, b, hb2, hab, ?_⟩
    rw [hblue, union_empty, mem_sdiff, mk_mem_boardEdges]
    refine ⟨hab, fun h3 => ?_⟩
    obtain ⟨u, hu, h4⟩ := mem_image.1 h3
    rcases Sym2.eq_iff.1 h4 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hv ‹_›
  clear hopen hopen' hleaf
  obtain _ | k := k
  · omega
  rw [firstWins_breaker hne']
  intro S hS hSc
  refine ih k (by omega) _ _ hv' ?_ ?_
  · have h2 := card_union_le blue S
    have h3 : S.card ≤ q := hSc.le.trans (min_le_left _ _)
    rw [hcard, add_mul]
    omega
  · rcases hf with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
    · refine Or.inl ⟨h2, ?_⟩
      have h5 : 1 ≤ S.card := by rw [hSc]; exact le_min h2 h1'
      have h6 : boardEdges n \ (star v (insert w L) ∪ (blue ∪ S)) =
          (boardEdges n \ (star v (insert w L) ∪ blue)) \ S := by
        ext x
        simp only [mem_sdiff, mem_union]
        tauto
      rw [h6, card_sdiff_of_subset hS]
      omega
    · have := hq0 h2
      exact Or.inr ⟨h2, by omega, by omega⟩

/-- The lower bound with a hypothesis in whole numbers: `(2q+3)² < 8(n-1)` means `q < √(2n-2) - 3/2`. -/
theorem makerWins_of_sq_lt (hn : 4 ≤ n) (hq : (2 * q + 3) ^ 2 < 8 * (n - 1)) : MakerWins n q := by
  have h := firstWins_star hn hq (v := ⟨0, by omega⟩) (boardEdges n).card ∅ ∅ (notMem_empty _) (by simp) ?_
  · exact h
  · rcases Nat.eq_zero_or_pos q with h0 | h0
    · refine Or.inr ⟨h0, by simp, ?_⟩
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      have h6 : Nat.choose 4 2 ≤ Nat.choose n 2 := Nat.choose_le_choose 2 hn
      have h7 : Nat.choose 4 2 = 6 := rfl
      omega
    · exact Or.inl ⟨h0, card_le_card sdiff_subset⟩

/-- The lower bound in Theorem `T` of the text: Maker wins if `n ≥ 4` and `q < √(2n-2) - 3/2`. -/
theorem lowerBound : LowerBound := by
  intro n q hn hq
  refine makerWins_of_sq_lt hn ?_
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (q : ℝ) + 3 / 2 < √(2 * n - 2) := by linarith
  have h2 := (Real.lt_sqrt (by positivity)).1 h1
  have h3 : ((2 * q + 3) ^ 2 : ℝ) < 8 * (n - 1) := by linarith
  have h4 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← h4] at h3
  exact_mod_cast h3

end TriangleGame
