module

public import TriangleGame.Game
public import Mathlib.Tactic

/-!
# Positions and what Maker can force

`Force q G p` says that Maker, who is to move in the position `p`, can force a position (with him to move) with
the property `G`, or win on the way. See `BLUEPRINT.md`.
-/

@[expose] public section

open Finset Erdos778

namespace TriangleGame.Lead

variable {n q : ℕ}

/-- A position: Maker's pairs and Breaker's pairs. -/
structure Pos (n : ℕ) where
  /-- Maker's pairs. -/
  red : Finset (Sym2 (Fin n))
  /-- Breaker's pairs. -/
  blue : Finset (Sym2 (Fin n))

/-- The open pairs. -/
def Pos.opn (p : Pos n) : Finset (Sym2 (Fin n)) := boardEdges n \ (p.red ∪ p.blue)

/-- The position after Maker has played `e` and Breaker has answered with `S`. -/
def Pos.play (p : Pos n) (e : Sym2 (Fin n)) (S : Finset (Sym2 (Fin n))) : Pos n :=
  ⟨insert e p.red, p.blue ∪ S⟩

/-- The empty board. -/
def Pos.start (n : ℕ) : Pos n := ⟨∅, ∅⟩

theorem mem_opn {p : Pos n} {a b : Fin n} : s(a, b) ∈ p.opn ↔ a ≠ b ∧ s(a, b) ∉ p.red ∧ s(a, b) ∉ p.blue := by
  simp [Pos.opn, boardEdges]

/-- Maker can force a position with the property `G`, or win on the way. -/
inductive Force (q : ℕ) (G : Pos n → Prop) : Pos n → Prop
  | done {p : Pos n} : G p → Force q G p
  | threat {p : Pos n} {a b c : Fin n} : s(a, b) ∈ p.red → s(a, c) ∈ p.red → s(b, c) ∈ p.opn → Force q G p
  | move {p : Pos n} (e : Sym2 (Fin n)) : e ∈ p.opn →
      (∀ S ⊆ boardEdges n \ (insert e p.red ∪ p.blue), S.card ≤ q → Force q G (p.play e S)) → Force q G p

/-- Two strategies one after the other. -/
theorem Force.bind {G G' : Pos n → Prop} {p : Pos n} (h : Force q G p) (h' : ∀ p', G p' → Force q G' p') :
    Force q G' p := by
  induction h with
  | done hp => exact h' _ hp
  | threat h1 h2 h3 => exact .threat h1 h2 h3
  | move e he _ ih => exact .move e he ih

theorem Force.mono {G G' : Pos n → Prop} {p : Pos n} (h : Force q G p) (h' : ∀ p', G p' → G' p') : Force q G' p :=
  h.bind fun p' hp => .done (h' p' hp)

/-- What is true for every play that leads from `p` to `p'`. -/
structure Reach (q : ℕ) (p p' : Pos n) : Prop where
  red : p.red ⊆ p'.red
  blue : p.blue ⊆ p'.blue
  card : p'.blue.card + q * p.red.card ≤ p.blue.card + q * p'.red.card

theorem Reach.refl (p : Pos n) : Reach q p p := ⟨subset_rfl, subset_rfl, le_rfl⟩

theorem Reach.trans {p p' p'' : Pos n} (h : Reach q p p') (h' : Reach q p' p'') : Reach q p p'' :=
  ⟨h.red.trans h'.red, h.blue.trans h'.blue, by have := h.card; have := h'.card; omega⟩

theorem card_red_play {p : Pos n} {e : Sym2 (Fin n)} (he : e ∈ p.opn) (S : Finset (Sym2 (Fin n))) :
    (p.play e S).red.card = p.red.card + 1 := by
  refine card_insert_of_notMem fun h => ?_
  simp [Pos.opn, h] at he

theorem Reach.play {p : Pos n} {e : Sym2 (Fin n)} (he : e ∈ p.opn) {S : Finset (Sym2 (Fin n))} (hS : S.card ≤ q) :
    Reach q p (p.play e S) := by
  refine ⟨subset_insert _ _, subset_union_left, ?_⟩
  rw [card_red_play he, mul_add]
  have : (p.play e S).blue.card ≤ p.blue.card + S.card := card_union_le _ _
  omega

/-- One may use `Reach` in the goal. -/
theorem Force.reach {G : Pos n → Prop} {p : Pos n} (h : Force q G p) :
    Force q (fun p' => G p' ∧ Reach q p p') p := by
  induction h with
  | done hp => exact .done ⟨hp, .refl _⟩
  | threat h1 h2 h3 => exact .threat h1 h2 h3
  | move e he _ ih =>
    exact .move e he fun S hS hc => (ih S hS hc).mono fun p' hp => ⟨hp.1, (Reach.play he hc).trans hp.2⟩

/-- A loop with an invariant. -/
theorem Force.iterate {I : ℕ → Pos n → Prop} (M : ℕ) (h : ∀ i < M, ∀ p, I i p → Force q (I (i + 1)) p)
    {p : Pos n} (hp : I 0 p) : Force q (I M) p := by
  induction M with
  | zero => exact .done hp
  | succ M ih => exact (ih fun i hi => h i (hi.trans M.lt_succ_self)).bind (h M M.lt_succ_self)

/-- A smaller bias is better for Maker. -/
theorem Force.anti {G : Pos n → Prop} {p : Pos n} {q' : ℕ} (h : Force q G p) (hq : q' ≤ q) : Force q' G p := by
  induction h with
  | done hp => exact .done hp
  | threat h1 h2 h3 => exact .threat h1 h2 h3
  | move e he _ ih => exact .move e he fun S hS hc => ih S hS (hc.trans hq)

/-! ### The connection with `MakerWins` -/

/-- Maker's goal in the encoding of `Game.lean`. -/
abbrev Win (n : ℕ) : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop :=
  fun red _ ↦ ¬ (graphOf red).CliqueFree 3

section Rules

variable {p k : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop} {red blue : Finset (Sym2 (Fin n))}

theorem firstWins_full (h : boardEdges n \ (red ∪ blue) = ∅) (fuel : ℕ) (b : Bool) :
    FirstWins n p q win fuel b red blue ↔ win red blue := by
  cases fuel <;> simp only [FirstWins, h, ite_true]

theorem firstWins_true (h : boardEdges n \ (red ∪ blue) ≠ ∅) :
    FirstWins n p q win (k + 1) true red blue ↔ ∃ S ⊆ boardEdges n \ (red ∪ blue),
      S.card = min p (boardEdges n \ (red ∪ blue)).card ∧ FirstWins n p q win k false (red ∪ S) blue := by
  simp only [FirstWins, h, ite_true, ite_false]

theorem firstWins_false (h : boardEdges n \ (red ∪ blue) ≠ ∅) :
    FirstWins n p q win (k + 1) false red blue ↔ ∀ S ⊆ boardEdges n \ (red ∪ blue),
      S.card = min q (boardEdges n \ (red ∪ blue)).card → FirstWins n p q win k true red (blue ∪ S) := by
  simp only [FirstWins, h, ite_false, Bool.false_eq_true]

end Rules

/-- A triangle stays a triangle. -/
theorem firstWins_triangle (fuel : ℕ) (b : Bool) (red blue : Finset (Sym2 (Fin n))) (h : Win n red blue) :
    FirstWins n 1 q (Win n) fuel b red blue := by
  induction fuel generalizing b red blue with
  | zero => exact h
  | succ k ih =>
    by_cases hfree : boardEdges n \ (red ∪ blue) = ∅
    · exact (firstWins_full hfree _ _).2 h
    cases b
    · rw [firstWins_false hfree]
      exact fun S _ _ => ih _ _ _ h
    · rw [firstWins_true hfree]
      obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (min_le_right 1 (boardEdges n \ (red ∪ blue)).card)
      refine ⟨S, hS, hc, ih _ _ _ fun hf => h (hf.anti ?_)⟩
      exact SimpleGraph.fromEdgeSet_mono (by simp)

/-- Three pairs of a triangle. -/
theorem win_of_triangle {red blue : Finset (Sym2 (Fin n))} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : s(a, b) ∈ red) (h2 : s(a, c) ∈ red) (h3 : s(b, c) ∈ red) : Win n red blue := by
  intro h
  refine h {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨?_, ?_, ?_⟩) <;> rw [SimpleGraph.fromEdgeSet_adj]
  exacts [⟨mem_coe.2 h1, hab⟩, ⟨mem_coe.2 h2, hac⟩, ⟨mem_coe.2 h3, hbc⟩]

theorem firstWins_of_force (hq : 1 ≤ q) {p : Pos n} (h : Force q (fun _ => False) p) (hr : p.red ⊆ boardEdges n)
    (fuel : ℕ) (hf : p.opn.card ≤ fuel) : FirstWins n 1 q (Win n) fuel true p.red p.blue := by
  induction h generalizing fuel with
  | done hp => exact hp.elim
  | @threat p a b c h1 h2 h3 =>
    have hne : boardEdges n \ (p.red ∪ p.blue) ≠ ∅ := ne_empty_of_mem h3
    have h0 : 1 ≤ (boardEdges n \ (p.red ∪ p.blue)).card := card_pos.2 ⟨_, h3⟩
    change (boardEdges n \ (p.red ∪ p.blue)).card ≤ fuel at hf
    obtain _ | k := fuel
    · omega
    rw [firstWins_true hne, min_eq_left h0]
    refine ⟨{s(b, c)}, singleton_subset_iff.2 h3, card_singleton _, firstWins_triangle _ _ _ _ ?_⟩
    have hab : a ≠ b := by simpa [boardEdges] using hr h1
    have hac : a ≠ c := by simpa [boardEdges] using hr h2
    exact win_of_triangle hab hac (mem_opn.1 h3).1 (mem_union_left _ h1) (mem_union_left _ h2) (by simp)
  | @move p e he _ ih =>
    have hne : boardEdges n \ (p.red ∪ p.blue) ≠ ∅ := ne_empty_of_mem he
    have h0 : 1 ≤ (boardEdges n \ (p.red ∪ p.blue)).card := card_pos.2 ⟨_, he⟩
    change (boardEdges n \ (p.red ∪ p.blue)).card ≤ fuel at hf
    obtain _ | k := fuel
    · omega
    rw [firstWins_true hne, min_eq_left h0]
    refine ⟨{e}, singleton_subset_iff.2 he, card_singleton _, ?_⟩
    have hr' : insert e p.red ⊆ boardEdges n := insert_subset (mem_sdiff.1 he).1 hr
    rw [union_comm, ← insert_eq]
    -- One pair fewer is open.
    have hfree : boardEdges n \ (insert e p.red ∪ p.blue) = (boardEdges n \ (p.red ∪ p.blue)).erase e := by
      ext x
      simp only [mem_sdiff, mem_union, mem_insert, mem_erase]
      tauto
    have hfc : (boardEdges n \ (insert e p.red ∪ p.blue)).card + 1 =
        (boardEdges n \ (p.red ∪ p.blue)).card := by
      rw [hfree]; exact card_erase_add_one he
    by_cases hfull : boardEdges n \ (insert e p.red ∪ p.blue) = ∅
    · rw [firstWins_full hfull]
      have h1 := ih ∅ (empty_subset _) (by simp) hr' 0 (by simp only [Pos.opn, Pos.play, union_empty, hfull, card_empty, le_refl])
      exact h1
    have h2 : 1 ≤ (boardEdges n \ (insert e p.red ∪ p.blue)).card := card_pos.2 (nonempty_iff_ne_empty.2 hfull)
    obtain _ | k := k
    · omega
    rw [firstWins_false hfull]
    intro S hS hSc
    refine ih S hS (hSc.le.trans (min_le_left _ _)) hr' k ?_
    have h3 : 1 ≤ S.card := by rw [hSc]; exact le_min hq h2
    have h4 : (p.play e S).opn = (boardEdges n \ (insert e p.red ∪ p.blue)) \ S := by
      ext x
      simp only [Pos.opn, Pos.play, mem_sdiff, mem_union]
      tauto
    rw [h4, card_sdiff_of_subset hS]
    omega

theorem makerWins_of_force (hq : 1 ≤ q) (h : Force q (fun _ => False) (Pos.start n)) : MakerWins n q :=
  firstWins_of_force hq h (empty_subset _) _ (card_le_card sdiff_subset)

/-- If Breaker passes, Maker needs three turns. -/
theorem makerWins_zero (hn : 4 ≤ n) : MakerWins n 0 := by
  have hc : 6 ≤ (boardEdges n).card := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    exact Nat.choose_le_choose 2 hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hc
  -- One turn of Maker and the empty answer of Breaker.
  have key : ∀ (k : ℕ) (red : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)), e ∈ boardEdges n → e ∉ red →
      FirstWins n 1 0 (Win n) k true (insert e red) ∅ → FirstWins n 1 0 (Win n) (k + 2) true red ∅ := by
    intro k red e he hr h
    have h1 : e ∈ boardEdges n \ (red ∪ ∅) := by simp only [union_empty, mem_sdiff]; exact ⟨he, hr⟩
    rw [firstWins_true (ne_empty_of_mem h1), min_eq_left (card_pos.2 ⟨e, h1⟩)]
    refine ⟨{e}, singleton_subset_iff.2 h1, card_singleton _, ?_⟩
    rw [union_comm, ← insert_eq]
    by_cases hfull : boardEdges n \ (insert e red ∪ ∅) = ∅
    · rw [firstWins_full hfull] at h ⊢
      exact h
    rw [firstWins_false hfull]
    intro S _ hS
    rw [Nat.zero_min, card_eq_zero] at hS
    rwa [hS, union_empty]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  unfold MakerWins BiasedFirstWins
  rw [hm, show 6 + m = (((m + 2) + 2) + 2) by omega]
  refine key _ _ s(a, b) (by simp [boardEdges, hab]) (notMem_empty _) ?_
  refine key _ _ s(a, c) (by simp [boardEdges, hac]) ?_ ?_
  · simp only [insert_empty_eq, mem_singleton, Sym2.eq_iff]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    exacts [hbc h.symm, hab h]
  refine key _ _ s(b, c) (by simp [boardEdges, hbc]) ?_ ?_
  · simp only [insert_empty_eq, mem_insert, mem_singleton, Sym2.eq_iff]
    rintro ((⟨h, -⟩ | ⟨h, -⟩) | (⟨h, -⟩ | ⟨-, h⟩))
    exacts [hab h.symm, hbc h, hab h.symm, hac h.symm]
  exact firstWins_triangle _ _ _ _ (win_of_triangle hab hac hbc (by simp) (by simp) (by simp))

end TriangleGame.Lead
