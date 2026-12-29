module

public import TriangleGame.Board.StratCongr

/-!
# Breaker's answer to one play of Maker

`stratTurn` is the answer as a function of the data of the position; `stratResp` puts in the data of a course.
In the steps (3)-(5) Breaker chooses among all pairs that were open after Maker's play, so a pair may be chosen in
several steps; this only makes the number of claims smaller.
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- `k` elements of `S`, or all of them if there are fewer. -/
noncomputable def stratGrab {E : Type*} (S : Finset E) (k : ℕ) : Finset E :=
  if h : k ≤ S.card then (exists_subset_card_eq h).choose else S

theorem stratGrab_sub {E : Type*} (S : Finset E) (k : ℕ) : stratGrab S k ⊆ S := by
  unfold stratGrab
  split_ifs with h
  · exact (exists_subset_card_eq h).choose_spec.1
  · exact subset_rfl

theorem stratGrab_card {E : Type*} (S : Finset E) (k : ℕ) : (stratGrab S k).card ≤ k := by
  unfold stratGrab
  split_ifs with h
  · exact (exists_subset_card_eq h).choose_spec.2.le
  · omega

theorem stratGrab_or {E : Type*} (S : Finset E) (k : ℕ) : stratGrab S k = S ∨ (stratGrab S k).card = k := by
  unfold stratGrab
  split_ifs with h
  · exact Or.inr (exists_subset_card_eq h).choose_spec.2
  · exact Or.inl rfl

variable {n : ℕ}

/-! ### The answer -/

section Answer

variable (K : Cst) (Z : Str) (rule : Finset (Pr n) → ℕ → Finset (Pr n)) (O red : Finset (Pr n))
  (L : Fin n → Finset (Fin n)) (fast : ℕ → Fin n → Fin n → Prop) (dirty : ℕ → Fin n → Prop) (t : ℕ) (e : Pr n)

/-- Step (1): all threats. -/
def stratThr : Finset (Pr n) := (threats red O e).erase e

/-- Step (2): the free claims. -/
noncomputable def stratFree : Finset (Pr n) :=
  if K.q n - (stratThr O red e).card ≤ (O.erase e \ stratThr O red e).card then
    rule (O.erase e \ stratThr O red e) (K.q n - (stratThr O red e).card)
  else O.erase e \ stratThr O red e

open Classical in
/-- Step (3): fast pairs. -/
noncomputable def stratFast : Finset (Pr n) :=
  (univ.filter fun v => v ∈ e).biUnion fun v =>
    ((range (t + 1)).filter fun w => Z.ck K n w ≤ t ∧ t < Z.ck K n (w + 2)).biUnion fun w =>
      stratGrab ((O.erase e).filter fun e' => ∃ z, e' = s(v, z) ∧ fast w v z) ⌈K.ρ * K.q n / 20⌉₊

open Classical in
/-- Step (4): pairs with a large `Z`. -/
noncomputable def stratBig : Finset (Pr n) :=
  (univ.filter fun v => v ∈ e).biUnion fun v =>
    stratGrab ((O.erase e).filter fun e' => ∃ y, e' = s(v, y) ∧
      1 - 3 / 4 * K.δ ≤ Zg K (insert e red) (O.erase e) v y) ⌈K.ρ * K.q n / 20⌉₊

open Classical in
/-- Step (5): pairs at flagged vertices. -/
noncomputable def stratKill : Finset (Pr n) :=
  ((range (t + 1)).filter fun w => Z.ck K n w ≤ t ∧ t < Z.ck K n (w + 1)).biUnion fun w =>
    stratGrab ((O.erase e).filter fun e' => ∃ x ∈ e', dirty w x) ⌈K.ρ * K.q n / 8⌉₊

/-- The claims of the steps (1)-(5). -/
noncomputable def stratPre : Finset (Pr n) :=
  stratThr O red e ∪ stratFree K rule O red e ∪
    (stratFast K Z O fast t e ∪ stratBig K O red e ∪ stratKill K Z O dirty t e)

/-- The turn in which Maker plays `e`. -/
noncomputable def stratTurn : Turn (Pr n) where
  m := e
  free := stratFree K rule O red e
  pre := stratPre K Z rule O red fast dirty t e
  cl := stratPre K Z rule O red fast dirty t e ∪
    sixClaims (insert e red) (O \ insert e (stratPre K Z rule O red fast dirty t e))
      (serve K fun x => (loadMid L e (stratPre K Z rule O red fast dirty t e) x).card)
      (loadMid L e (stratPre K Z rule O red fast dirty t e))

theorem stratThr_sub : stratThr O red e ⊆ O.erase e :=
  erase_subset_erase _ (filter_subset _ _)

variable {rule} in
theorem stratFree_sub (hr : ∀ O f, rule O f ⊆ O) : stratFree K rule O red e ⊆ O.erase e \ stratThr O red e := by
  unfold stratFree
  split_ifs
  · exact hr _ _
  · exact subset_rfl

theorem stratFast_sub : stratFast K Z O fast t e ⊆ O.erase e := by
  classical
  exact biUnion_subset.2 fun _ _ => biUnion_subset.2 fun _ _ => (stratGrab_sub _ _).trans (filter_subset _ _)

theorem stratBig_sub : stratBig K O red e ⊆ O.erase e := by
  classical
  exact biUnion_subset.2 fun _ _ => (stratGrab_sub _ _).trans (filter_subset _ _)

theorem stratKill_sub : stratKill K Z O dirty t e ⊆ O.erase e := by
  classical
  exact biUnion_subset.2 fun _ _ => (stratGrab_sub _ _).trans (filter_subset _ _)

variable {rule} in
theorem stratPre_sub (hr : ∀ O f, rule O f ⊆ O) : stratPre K Z rule O red fast dirty t e ⊆ O.erase e :=
  union_subset (union_subset (stratThr_sub O red e) ((stratFree_sub K O red e hr).trans sdiff_subset))
    (union_subset (union_subset (stratFast_sub K Z O fast t e) (stratBig_sub K O red e))
      (stratKill_sub K Z O dirty t e))

theorem strat_sixClaims_sub (red O : Finset (Pr n)) (B : Finset (Fin n)) (L : Fin n → Finset (Fin n)) :
    sixClaims red O B L ⊆ O := by
  intro x hx
  obtain ⟨a, -, hx⟩ := mem_biUnion.1 hx
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
  exact (mem_filter.1 (mem_filter.1 hk).1).2

variable {rule} in
theorem stratTurn_cl_sub (hr : ∀ O f, rule O f ⊆ O) :
    (stratTurn K Z rule O red L fast dirty t e).cl ⊆ O.erase e := by
  refine union_subset (stratPre_sub K Z O red fast dirty t e hr) ((strat_sixClaims_sub _ _ _ _).trans ?_)
  intro x hx
  simp only [mem_sdiff, mem_insert, not_or] at hx
  exact mem_erase.2 ⟨hx.2.1, hx.1⟩

/-! ### The number of claims -/

theorem strat_card_mem (e : Pr n) (S : Finset (Fin n)) (h : ∀ v ∈ S, v ∈ e) : S.card ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    refine (card_le_card (t := {a, b}) fun v hv => ?_).trans card_le_two
    simpa using h v hv

theorem strat_card_window2 {c : ℕ → ℕ} (hc : StrictMono c) (t : ℕ) :
    ((range (t + 1)).filter fun w => c w ≤ t ∧ t < c (w + 2)).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := two_lt_card_iff.1 h
  have key : ∀ u v, u ∈ (range (t + 1)).filter (fun w => c w ≤ t ∧ t < c (w + 2)) →
      v ∈ (range (t + 1)).filter (fun w => c w ≤ t ∧ t < c (w + 2)) → u < v + 2 := fun u v hu hv =>
    hc.lt_iff_lt.1 ((mem_filter.1 hu).2.1.trans_lt (mem_filter.1 hv).2.2)
  have := key a b ha hb; have := key b a hb ha; have := key a d ha hd; have := key d a hd ha
  have := key b d hb hd; have := key d b hd hb
  omega

theorem strat_card_window1 {c : ℕ → ℕ} (hc : StrictMono c) (t : ℕ) :
    ((range (t + 1)).filter fun w => c w ≤ t ∧ t < c (w + 1)).card ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  have := hc.lt_iff_lt.1 ((mem_filter.1 ha).2.1.trans_lt (mem_filter.1 hb).2.2)
  have := hc.lt_iff_lt.1 ((mem_filter.1 hb).2.1.trans_lt (mem_filter.1 ha).2.2)
  omega

theorem stratFast_card (hc : StrictMono fun w => Z.ck K n w) :
    (stratFast K Z O fast t e).card ≤ 2 * (2 * ⌈K.ρ * K.q n / 20⌉₊) := by
  classical
  refine (card_biUnion_le_card_mul _ _ (2 * ⌈K.ρ * K.q n / 20⌉₊) fun v _ => ?_).trans
    (Nat.mul_le_mul_right _ (strat_card_mem e _ fun _ hv => (mem_filter.1 hv).2))
  exact (card_biUnion_le_card_mul _ _ ⌈K.ρ * K.q n / 20⌉₊ fun w _ => stratGrab_card _ _).trans
    (Nat.mul_le_mul_right _ (strat_card_window2 hc t))

theorem stratBig_card : (stratBig K O red e).card ≤ 2 * ⌈K.ρ * K.q n / 20⌉₊ :=
  (card_biUnion_le_card_mul _ _ ⌈K.ρ * K.q n / 20⌉₊ fun _ _ => stratGrab_card _ _).trans
    (Nat.mul_le_mul_right _ (strat_card_mem e _ fun _ hv => (mem_filter.1 hv).2))

theorem stratKill_card (hc : StrictMono fun w => Z.ck K n w) :
    (stratKill K Z O dirty t e).card ≤ 1 * ⌈K.ρ * K.q n / 8⌉₊ :=
  (card_biUnion_le_card_mul _ _ ⌈K.ρ * K.q n / 8⌉₊ fun _ _ => stratGrab_card _ _).trans
    (Nat.mul_le_mul_right _ (strat_card_window1 hc t))

variable {rule} in
/-- The number of the free claims, if there are at most `q` threats. -/
theorem stratFree_card (hr : ∀ O f, f ≤ O.card → (rule O f).card = f) (hq : (stratThr O red e).card ≤ K.q n) :
    (stratFree K rule O red e).card + (stratThr O red e).card ≤ K.q n := by
  unfold stratFree
  split_ifs with h
  · rw [hr _ _ h]; omega
  · omega

variable {rule} in
/-- Either the free claims are chosen by the rule, or all pairs are claimed. -/
theorem stratFree_or (hr : ∀ O f, f ≤ O.card → (rule O f).card = f) (hq : (stratThr O red e).card ≤ K.q n) :
    ((stratFree K rule O red e).card + (stratThr O red e).card = K.q n ∧ stratFree K rule O red e =
      rule (O.erase e \ stratThr O red e) (stratFree K rule O red e).card) ∨
    O.erase e ⊆ stratThr O red e ∪ stratFree K rule O red e := by
  by_cases h : K.q n - (stratThr O red e).card ≤ (O.erase e \ stratThr O red e).card
  · have h1 : stratFree K rule O red e =
        rule (O.erase e \ stratThr O red e) (K.q n - (stratThr O red e).card) := ite_eq_left h
    have h2 := hr _ _ h
    rw [← h1] at h2
    exact Or.inl ⟨by omega, by rw [h2]; exact h1⟩
  · right
    rw [stratFree, ite_eq_right h]
    intro x hx
    simp only [mem_union, mem_sdiff]
    tauto

end Answer

/-- Breaker's answer to Maker's play `e` in turn `t` of the course `P`. -/
noncomputable def stratResp (K : Cst) (Z : Str) (rule : Course (Pr n) → ℕ → Finset (Pr n) → ℕ → Finset (Pr n))
    (P : Course (Pr n)) (t : ℕ) (e : Pr n) : Turn (Pr n) :=
  stratTurn K Z (rule P t) (op P t) (redAt P t) (load K P t)
    (fun w => IsFast K Z (Function.update P t ⟨e, ∅, ∅, ∅⟩) w t)
    (fun w x => Z.ck K n w ≤ t ∧ ¬ Clean K Z P (Z.ck K n w) x) t e

theorem stratResp_adapted (K : Cst) (Z : Str) (rule : Course (Pr n) → ℕ → Finset (Pr n) → ℕ → Finset (Pr n))
    (hr : ∀ O f, Adapted fun P t => rule P t O f) (e : Pr n) : Adapted fun P t => stratResp K Z rule P t e := by
  intro P P' t h
  have h1 : rule P t = rule P' t := by funext O f; exact hr O f P P' t h
  have h2 : (fun w => IsFast K Z (Function.update P t ⟨e, ∅, ∅, ∅⟩) w t) =
      fun w => IsFast K Z (Function.update P' t ⟨e, ∅, ∅, ∅⟩) w t := by
    funext w
    refine strat_isFast K Z fun s hs => ?_
    obtain hs | rfl := (Nat.lt_succ_iff.1 hs).lt_or_eq
    · rw [Function.update_of_ne hs.ne, Function.update_of_ne hs.ne, h s hs]
    · rw [Function.update_self, Function.update_self]
  have h3 : (fun w x => Z.ck K n w ≤ t ∧ ¬ Clean K Z P (Z.ck K n w) x) =
      fun w x => Z.ck K n w ≤ t ∧ ¬ Clean K Z P' (Z.ck K n w) x := by
    funext w x
    refine propext (and_congr_right fun hw => not_congr ?_)
    exact strat_clean K Z (fun s hs => h s (hs.trans_le hw)) x
  simp only [stratResp, h1, h2, h3, strat_op h, redAt_congr h, strat_load K h]

end TriangleGame
