module

public import TriangleGame.Game
public import TriangleGame.Board.Turn

/-!
# A strategy that keeps an invariant beats Maker

The strategy tracks a position of its own. In the real game Breaker claims at least the pairs of the tracked
position and fills up his turn with arbitrary pairs, because the rules demand exactly `min q k` of the `k` free
pairs. So the tracked position may have fewer blue pairs than the real one, and extra claims never hurt
(this is used at the end of Section `B:secend` of the text).
-/

@[expose] public section

open Finset Erdos778

namespace TriangleGame

section Rules

variable {n p q k : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
  {red blue : Finset (Sym2 (Fin n))}

theorem firstWins_of_full (h : boardEdges n \ (red ∪ blue) = ∅) (fuel : ℕ) (b : Bool) :
    FirstWins n p q win fuel b red blue ↔ win red blue := by
  cases fuel <;> simp only [FirstWins, h, ite_true]

theorem firstWins_maker (h : boardEdges n \ (red ∪ blue) ≠ ∅) :
    FirstWins n p q win (k + 1) true red blue ↔ ∃ S ⊆ boardEdges n \ (red ∪ blue),
      S.card = min p (boardEdges n \ (red ∪ blue)).card ∧ FirstWins n p q win k false (red ∪ S) blue := by
  simp only [FirstWins, h, ite_true, ite_false]

theorem firstWins_breaker (h : boardEdges n \ (red ∪ blue) ≠ ∅) :
    FirstWins n p q win (k + 1) false red blue ↔ ∀ S ⊆ boardEdges n \ (red ∪ blue),
      S.card = min q (boardEdges n \ (red ∪ blue)).card → FirstWins n p q win k true red (blue ∪ S) := by
  simp only [FirstWins, h, ite_false, Bool.false_eq_true]

end Rules

section Invariant

variable {n q : ℕ} {σ : Type*} {red blue : σ → Finset (Sym2 (Fin n))} {Inv : σ → Prop}

/-- The induction behind `not_makerWins_of_invariant`: Maker is to move in a position with the red pairs of `s`
and at least the blue pairs of `s`. -/
private theorem not_firstWins_of_invariant
    (tf : ∀ s, Inv s → (graphOf (red s)).CliqueFree 3)
    (step : ∀ s, Inv s → ∀ e ∈ boardEdges n \ (red s ∪ blue s), ∃ s', Inv s' ∧
      red s' = insert e (red s) ∧ blue s ⊆ blue s' ∧ blue s' ⊆ boardEdges n \ red s' ∧
      (blue s' \ blue s).card ≤ q) :
    ∀ (fuel : ℕ) (s : σ) (b : Finset (Sym2 (Fin n))), Inv s → blue s ⊆ b →
      ¬ FirstWins n 1 q (fun red _ ↦ ¬ (graphOf red).CliqueFree 3) fuel true (red s) b := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro s b hs hb hW
  obtain _ | k := fuel
  · exact hW (tf s hs)
  by_cases hfree : boardEdges n \ (red s ∪ b) = ∅
  · exact (firstWins_of_full hfree _ _).1 hW (tf s hs)
  rw [firstWins_maker hfree] at hW
  obtain ⟨S, hS, hSc, hW⟩ := hW
  have h1 : 1 ≤ (boardEdges n \ (red s ∪ b)).card := card_pos.2 (nonempty_iff_ne_empty.2 hfree)
  rw [min_eq_left h1, card_eq_one] at hSc
  obtain ⟨e, rfl⟩ := hSc
  have he := hS (mem_singleton_self e)
  have he' : e ∈ boardEdges n \ (red s ∪ blue s) :=
    sdiff_subset_sdiff subset_rfl (union_subset_union subset_rfl hb) he
  obtain ⟨s', hs', hr, hbb, hbs, hc⟩ := step s hs e he'
  rw [union_comm, ← insert_eq, ← hr] at hW
  obtain _ | k := k
  · exact hW (tf s' hs')
  by_cases hfree' : boardEdges n \ (red s' ∪ b) = ∅
  · exact (firstWins_of_full hfree' _ _).1 hW (tf s' hs')
  rw [firstWins_breaker hfree'] at hW
  -- Breaker claims the pairs of `s'` that are still free, and arbitrary further ones.
  have hsub : blue s' \ b ⊆ boardEdges n \ (red s' ∪ b) := by
    intro x hx
    have h2 := hbs (mem_sdiff.1 hx).1
    simp only [mem_sdiff, mem_union] at hx h2 ⊢
    tauto
  have hcard : (blue s' \ b).card ≤ min q (boardEdges n \ (red s' ∪ b)).card :=
    le_min ((card_le_card (sdiff_subset_sdiff subset_rfl hb)).trans hc) (card_le_card hsub)
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_subsuperset_card_eq hsub hcard (min_le_right _ _)
  refine ih k (by omega) s' (b ∪ S) hs' ?_ (hW S hS2 hS3)
  intro x hx
  by_cases hxb : x ∈ b
  · exact mem_union_left _ hxb
  · exact mem_union_right _ (hS1 (mem_sdiff.2 ⟨hx, hxb⟩))

/-- Breaker wins if he has a strategy that keeps an invariant `Inv` under which Maker's graph has no triangle.
The states `s` of the strategy have a set `red s` of Maker's pairs and a set `blue s` of pairs that Breaker owns
for sure; in each turn the strategy adds at most `q` pairs to `blue s`. -/
theorem not_makerWins_of_invariant (n q : ℕ) {σ : Type*} (red blue : σ → Finset (Sym2 (Fin n)))
    (Inv : σ → Prop) (s₀ : σ) (h₀ : Inv s₀) (hr₀ : red s₀ = ∅) (hb₀ : blue s₀ = ∅)
    (tf : ∀ s, Inv s → (graphOf (red s)).CliqueFree 3)
    (step : ∀ s, Inv s → ∀ e ∈ boardEdges n \ (red s ∪ blue s), ∃ s', Inv s' ∧
      red s' = insert e (red s) ∧ blue s ⊆ blue s' ∧ blue s' ⊆ boardEdges n \ red s' ∧
      (blue s' \ blue s).card ≤ q) :
    ¬ MakerWins n q := by
  have h := not_firstWins_of_invariant tf step (boardEdges n).card s₀ ∅ h₀ hb₀.subset
  rwa [hr₀] at h

end Invariant

section Course

variable {E : Type*} [DecidableEq E]

/-- The first `T` turns of the course `P` are played by the rules, and Breaker's answers in them are those of
the strategy `resp`, whose value `resp P t e` is the turn `t` if Maker plays `e` in it. -/
def Follows (B : Finset E) (resp : Course E → ℕ → E → Turn E) (P : Course E) (T : ℕ) : Prop :=
  ∀ t < T, (P t).m ∈ opn B P t ∧ P t = resp P t (P t).m

/-- Maker's pairs at the start of turn `T`. -/
def redAt (P : Course E) (T : ℕ) : Finset E := (range T).image fun s => (P s).m

/-- Breaker's pairs at the start of turn `T`. -/
def blueAt (P : Course E) (T : ℕ) : Finset E := (range T).biUnion fun s => (P s).cl

theorem closedAt_eq (P : Course E) (T : ℕ) : closedAt P T = redAt P T ∪ blueAt P T := by
  ext x
  simp only [closedAt, redAt, blueAt, mem_biUnion, mem_insert, mem_union, mem_image, mem_range]
  constructor
  · rintro ⟨s, hs, h | h⟩
    · exact Or.inl ⟨s, hs, h.symm⟩
    · exact Or.inr ⟨s, hs, h⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, hs, Or.inl h.symm⟩
    · exact ⟨s, hs, Or.inr h⟩

theorem redAt_succ (P : Course E) (T : ℕ) : redAt P (T + 1) = insert (P T).m (redAt P T) := by
  simp [redAt, range_add_one]

theorem blueAt_succ (P : Course E) (T : ℕ) : blueAt P (T + 1) = (P T).cl ∪ blueAt P T := by
  simp [blueAt, range_add_one]

theorem closedAt_congr {P P' : Course E} {T : ℕ} (h : ∀ t < T, P t = P' t) : closedAt P T = closedAt P' T :=
  biUnion_congr rfl fun s hs => by rw [h s (mem_range.1 hs)]

theorem opn_congr {B : Finset E} {P P' : Course E} {T : ℕ} (h : ∀ t < T, P t = P' t) :
    opn B P T = opn B P' T := by
  rw [opn, opn, closedAt_congr h]

theorem redAt_congr {P P' : Course E} {T : ℕ} (h : ∀ t < T, P t = P' t) : redAt P T = redAt P' T :=
  image_congr fun s hs => by simp only [h s (by simpa using hs)]

theorem blueAt_congr {P P' : Course E} {T : ℕ} (h : ∀ t < T, P t = P' t) : blueAt P T = blueAt P' T :=
  biUnion_congr rfl fun s hs => by rw [h s (mem_range.1 hs)]

variable {B : Finset E} {resp : Course E → ℕ → E → Turn E}

theorem Follows.mono {P : Course E} {T t : ℕ} (h : Follows B resp P T) (ht : t ≤ T) : Follows B resp P t :=
  fun s hs => h s (hs.trans_le ht)

/-- Whether a course follows the strategy up to `T` depends only on the turns before `T`. -/
theorem Follows.congr (had : ∀ e, Adapted fun P t => resp P t e) {P P' : Course E} {T : ℕ}
    (h : ∀ t < T, P t = P' t) (hP : Follows B resp P T) : Follows B resp P' T := by
  intro t ht
  have h' : ∀ s < t, P s = P' s := fun s hs => h s (hs.trans ht)
  have h'' : resp P t (P t).m = resp P' t (P t).m := had _ P P' t h'
  rw [← opn_congr h', ← h t ht, ← h'']
  exact hP t ht

/-- The course with one more turn, in which Maker plays `e` and Breaker answers with the strategy. -/
theorem Follows.extend (had : ∀ e, Adapted fun P t => resp P t e) (hm : ∀ P t e, (resp P t e).m = e)
    {P : Course E} {T : ℕ} (hP : Follows B resp P T) {e : E} (he : e ∈ opn B P T) :
    Follows B resp (Function.update P T (resp P T e)) (T + 1) := by
  have h' : ∀ s < T, P s = Function.update P T (resp P T e) s := fun s hs => by
    rw [Function.update_of_ne hs.ne]
  intro t ht
  obtain ht | rfl := (Nat.lt_succ_iff.1 ht).lt_or_eq
  · exact hP.congr had h' t ht
  · rw [← opn_congr h', Function.update_self, hm]
    exact ⟨he, had e P _ t h'⟩

/-- A course that follows a strategy with legal answers is legal. -/
theorem Follows.legal
    (hcl : ∀ P T, Follows B resp P T → ∀ e ∈ opn B P T, (resp P T e).cl ⊆ (opn B P T).erase e)
    (hfree : ∀ P T, Follows B resp P T → ∀ e ∈ opn B P T, (resp P T e).free ⊆ (resp P T e).cl)
    {P : Course E} {T : ℕ} (hP : Follows B resp P T) : Legal B P T where
  maker_mem t ht := (hP t ht).1
  free_sub t ht := by
    have h := hfree P t (hP.mono ht.le) _ (hP t ht).1
    rwa [← (hP t ht).2] at h
  cl_sub t ht := by
    have h := hcl P t (hP.mono ht.le) _ (hP t ht).1
    rwa [← (hP t ht).2] at h

/-- Maker's and Breaker's pairs are disjoint. -/
theorem Follows.blueAt_subset
    (hcl : ∀ P T, Follows B resp P T → ∀ e ∈ opn B P T, (resp P T e).cl ⊆ (opn B P T).erase e)
    {P : Course E} {T : ℕ} (hP : Follows B resp P T) : blueAt P T ⊆ B \ redAt P T := by
  induction T with
  | zero => simp [blueAt]
  | succ T ih =>
    have h1 := ih (hP.mono T.le_succ)
    have h2 := (hP T T.lt_succ_self).1
    have h3 := hcl P T (hP.mono T.le_succ) _ h2
    rw [← (hP T T.lt_succ_self).2] at h3
    rw [blueAt_succ, redAt_succ]
    intro x hx
    simp only [opn, closedAt_eq, mem_sdiff, mem_union, mem_insert] at h2 ⊢
    obtain hx | hx := mem_union.1 hx
    · have h4 := h3 hx
      simp only [opn, closedAt_eq, mem_erase, mem_sdiff, mem_union] at h4
      tauto
    · have h4 := h1 hx
      simp only [mem_sdiff] at h4
      refine ⟨h4.1, ?_⟩
      rintro (rfl | h5)
      · tauto
      · exact h4.2 h5

end Course

/-- Breaker wins if he has a strategy `resp` that may use the whole history of the game, whose claims are legal
and at most `q` per turn, and that never lets Maker have a triangle. -/
theorem not_makerWins_of_course (n q : ℕ)
    (resp : Course (Sym2 (Fin n)) → ℕ → Sym2 (Fin n) → Turn (Sym2 (Fin n)))
    (had : ∀ e, Adapted fun P t => resp P t e) (hm : ∀ P t e, (resp P t e).m = e)
    (hcl : ∀ P T, Follows (boardEdges n) resp P T → ∀ e ∈ opn (boardEdges n) P T,
      (resp P T e).cl ⊆ (opn (boardEdges n) P T).erase e ∧ (resp P T e).cl.card ≤ q)
    (tf : ∀ P T, Follows (boardEdges n) resp P T → (graphOf (redAt P T)).CliqueFree 3) :
    ¬ MakerWins n q := by
  have hcl' := fun P T hP e he => (hcl P T hP e he).1
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · -- There is no course, because there are no pairs.
    refine not_makerWins_of_invariant 0 q (σ := Unit) (fun _ => ∅) (fun _ => ∅) (fun _ => True) ()
      trivial rfl rfl (fun _ _ t ht => ?_) (fun _ _ e _ => ?_)
    · obtain ⟨a, -⟩ := card_pos.1 (by rw [ht.card_eq]; norm_num : 0 < t.card)
      exact a.elim0
    · exact e.ind fun a _ => a.elim0
  have e₀ : Sym2 (Fin n) := s(⟨0, hn⟩, ⟨0, hn⟩)
  refine not_makerWins_of_invariant n q (σ := Course (Sym2 (Fin n)) × ℕ) (fun s => redAt s.1 s.2)
    (fun s => blueAt s.1 s.2) (fun s => Follows (boardEdges n) resp s.1 s.2)
    (fun _ => { m := e₀, free := ∅, cl := ∅, pre := ∅ }, 0)
    (fun t ht => absurd ht t.not_lt_zero) (by simp [redAt]) (by simp [blueAt]) (fun s hs => tf _ _ hs) ?_
  rintro ⟨P, T⟩ hP e he
  dsimp only at hP he ⊢
  rw [← closedAt_eq] at he
  have h' : ∀ s < T, P s = Function.update P T (resp P T e) s := fun s hs => by
    rw [Function.update_of_ne hs.ne]
  have hF := Follows.extend had hm hP he
  refine ⟨(Function.update P T (resp P T e), T + 1), hF, ?_, ?_, hF.blueAt_subset hcl', ?_⟩ <;> dsimp only
  · rw [redAt_succ, Function.update_self, hm, ← redAt_congr h']
  · rw [blueAt_succ, ← blueAt_congr h']
    exact subset_union_right
  · rw [blueAt_succ, ← blueAt_congr h', Function.update_self]
    refine (card_le_card ?_).trans (hcl P T hP e he).2
    intro x hx
    simp only [mem_sdiff, mem_union] at hx
    tauto

end TriangleGame
