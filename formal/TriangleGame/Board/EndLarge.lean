module

public import TriangleGame.Board.EndMono

/-!
# From one pair with a large `Z` to many

This is the paragraph with `t₁` and `x*` in the last section of the text.
-/

@[expose] public section

open Finset

namespace TriangleGame.EndPart

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T : ℕ}

theorem closedAt_mono {E : Type*} [DecidableEq E] (P : Course E) : Monotone (closedAt P) := fun _ _ h =>
  biUnion_subset_biUnion_of_subset_left _ (range_mono h)

theorem op_anti (P : Course (Pr n)) : Antitone (op P) := fun _ _ h => sdiff_subset_sdiff subset_rfl (closedAt_mono P h)

theorem ne_maker_of_op {t : ℕ} {e : Pr n} (h : e ∈ op P (t + 1)) : e ≠ (P t).m := by
  rintro rfl
  exact (mem_sdiff.1 h).2 (mem_biUnion.2 ⟨t, self_mem_range_succ t, mem_insert_self _ _⟩)

theorem not_mem_cl_of_op {t : ℕ} {e : Pr n} (h : e ∈ op P (t + 1)) : e ∉ (P t).cl := fun h' =>
  (mem_sdiff.1 h).2 (mem_biUnion.2 ⟨t, self_mem_range_succ t, mem_insert_of_mem h'⟩)

theorem mem_Nb {A : Finset (Pr n)} {x y : Fin n} : y ∈ Nb A x ↔ s(x, y) ∈ A := by simp [Nb]

theorem Nb_mono {A B : Finset (Pr n)} (h : A ⊆ B) (x : Fin n) : Nb A x ⊆ Nb B x := fun _ hy =>
  mem_Nb.2 (h (mem_Nb.1 hy))

/-- `Z` is monotone in the open pairs. -/
theorem Zg_mono (K : Cst) (red : Finset (Pr n)) {O O' : Finset (Pr n)} (h : O ⊆ O') (x y : Fin n) :
    Zg K red O x y ≤ Zg K red O' x y := by
  have : Sc red O x y ≤ Sc red O' x y := add_le_add
    (card_le_card (inter_subset_inter subset_rfl (Nb_mono h y)))
    (card_le_card (inter_subset_inter subset_rfl (Nb_mono h x)))
  unfold Zg
  gcongr

/-- One more Maker pair at `x` adds one neighbour, at most. -/
theorem Nb_insert_subset (A : Finset (Pr n)) (e : Pr n) (x : Fin n) :
    ∃ z, Nb (insert e A) x ⊆ insert z (Nb A x) := by
  by_cases h : x ∈ e
  · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 h
    refine ⟨z, fun y hy => ?_⟩
    rw [mem_Nb, mem_insert, Sym2.congr_right] at hy
    rw [mem_insert, mem_Nb]
    exact hy
  · refine ⟨x, fun y hy => mem_insert_of_mem ?_⟩
    rw [mem_Nb, mem_insert] at hy
    refine mem_Nb.2 (hy.resolve_left ?_)
    rintro rfl
    exact h (Sym2.mem_mk_left x y)

theorem Nb_insert_of_notMem (A : Finset (Pr n)) {e : Pr n} {x : Fin n} (h : x ∉ e) :
    Nb (insert e A) x = Nb A x := by
  ext y
  rw [mem_Nb, mem_Nb, mem_insert, or_iff_right]
  rintro rfl
  exact h (Sym2.mem_mk_left x y)

/-- A pair of Maker away from `x` and `y` does not change `Z(x,y)`. -/
theorem Zg_insert_eq (K : Cst) (red O : Finset (Pr n)) {e : Pr n} {x y : Fin n} (hx : x ∉ e) (hy : y ∉ e) :
    Zg K (insert e red) O x y = Zg K red O x y := by
  simp only [Zg, Sc, Nb_insert_of_notMem red hx, Nb_insert_of_notMem red hy]

/-- A pair of Maker other than `xy` raises `Z(x,y)` by at most `2/q`. -/
theorem Zg_insert_le (K : Cst) (red O : Finset (Pr n)) {e : Pr n} {x y : Fin n} (hxy : x ≠ y) (he : e ≠ s(x, y)) :
    Zg K (insert e red) O x y ≤ Zg K red O x y + 2 / K.q n := by
  have hside : ∀ {x y : Fin n}, y ∉ e →
      (Nb (insert e red) x ∩ Nb O y).card + (Nb (insert e red) y ∩ Nb O x).card ≤ Sc red O x y + 1 ∧
      (Nb (insert e red) x).card ≤ (Nb red x).card + 1 ∧ (Nb red x).card ≤ (Nb (insert e red) x).card := by
    intro x y hy
    obtain ⟨z, hz⟩ := Nb_insert_subset red e x
    rw [Nb_insert_of_notMem red hy, Sc]
    have h1 : Nb (insert e red) x ∩ Nb O y ⊆ insert z (Nb red x ∩ Nb O y) := by
      intro w hw
      have h2 := hz (mem_inter.1 hw).1
      have h3 := (mem_inter.1 hw).2
      simp only [mem_insert, mem_inter] at h2 ⊢
      tauto
    have h4 := (card_le_card h1).trans (card_insert_le _ _)
    exact ⟨by omega, (card_le_card hz).trans (card_insert_le _ _), card_le_card (Nb_mono (subset_insert _ _) x)⟩
  have hlip : ∀ {a b : ℕ}, a ≤ b + 1 → b ≤ a → K.hb ((a : ℝ) / K.q n) ≤ K.hb ((b : ℝ) / K.q n) + 1 / K.q n := by
    intro a b h1 h2
    have h3 := (abs_le.1 (K.hb_lip ((a : ℝ) / K.q n) ((b : ℝ) / K.q n) (by positivity) (by positivity))).2
    have h4 : (b : ℝ) / K.q n ≤ (a : ℝ) / K.q n := by gcongr
    have h5 : (a : ℝ) / K.q n ≤ (b : ℝ) / K.q n + 1 / K.q n := by
      rw [← add_div]; gcongr; exact_mod_cast h1
    rw [abs_of_nonneg (by linarith)] at h3
    linarith
  have hsc : ∀ {a b : ℕ}, a ≤ b + 1 → (a : ℝ) / K.q n ≤ (b : ℝ) / K.q n + 1 / K.q n := by
    intro a b h1
    rw [← add_div]; gcongr; exact_mod_cast h1
  have h1q : (0 : ℝ) ≤ 1 / K.q n := by positivity
  have h2q : (2 : ℝ) / K.q n = 1 / K.q n + 1 / K.q n := by ring
  by_cases hy : y ∈ e
  · by_cases hx : x ∈ e
    · exact absurd ((Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩) he
    · obtain ⟨h1, h2, h3⟩ := hside (x := y) (y := x) hx
      have h4 := hsc (a := Sc (insert e red) O x y) (b := Sc red O x y) (by unfold Sc at h1 ⊢; omega)
      have h5 := hlip h2 h3
      simp only [Zg, Nb_insert_of_notMem red hx] at h4 ⊢
      rw [h2q]
      have h6 := le_max_left (K.hb ((Nb red x).card / K.q n)) (K.hb ((Nb red y).card / K.q n))
      have h7 := le_max_right (K.hb ((Nb red x).card / K.q n)) (K.hb ((Nb red y).card / K.q n))
      have := max_le (a := K.hb ((Nb red x).card / K.q n)) (b := K.hb ((Nb (insert e red) y).card / K.q n))
        (c := max (K.hb ((Nb red x).card / K.q n)) (K.hb ((Nb red y).card / K.q n)) + 1 / K.q n)
        (by linarith) (by linarith)
      linarith
  · obtain ⟨h1, h2, h3⟩ := hside (x := x) (y := y) hy
    have h4 := hsc (a := Sc (insert e red) O x y) (b := Sc red O x y) (by unfold Sc at h1 ⊢; omega)
    have h5 := hlip h2 h3
    simp only [Zg, Nb_insert_of_notMem red hy] at h4 ⊢
    rw [h2q]
    have h6 := le_max_left (K.hb ((Nb red x).card / K.q n)) (K.hb ((Nb red y).card / K.q n))
    have h7 := le_max_right (K.hb ((Nb red x).card / K.q n)) (K.hb ((Nb red y).card / K.q n))
    have := max_le (a := K.hb ((Nb (insert e red) x).card / K.q n)) (b := K.hb ((Nb red y).card / K.q n))
      (c := max (K.hb ((Nb red x).card / K.q n)) (K.hb ((Nb red y).card / K.q n)) + 1 / K.q n)
      (by linarith) (by linarith)
    linarith

theorem ne_of_mem_op {t : ℕ} {x y : Fin n} (h : s(x, y) ∈ op P t) : x ≠ y := by
  have := (mem_sdiff.1 h).1
  simpa using this

/-- In a turn in which `xy` stays open, `Z(x,y)` grows by at most `2/q`, and only if `x` or `y` is played. -/
theorem Zt_succ_le (K : Cst) {t : ℕ} {x y : Fin n} (h : s(x, y) ∈ op P (t + 1)) :
    Zt K P (t + 1) x y ≤ Zt K P t x y + if x ∈ (P t).m ∨ y ∈ (P t).m then 2 / (K.q n : ℝ) else 0 := by
  have h1 := Zg_mono K (redAt P (t + 1)) (op_anti P t.le_succ) x y
  unfold Zt
  rw [redAt_succ] at h1 ⊢
  refine h1.trans ?_
  split_ifs with h2
  · exact Zg_insert_le K _ _ (ne_of_mem_op h) (ne_maker_of_op h).symm
  · push Not at h2
    rw [Zg_insert_eq K _ _ h2.1 h2.2, add_zero]

/-- The growth of `Z(x,y)` from `t₁` to `T`. -/
theorem Zt_le_add (K : Cst) {t₁ T : ℕ} (hT : t₁ ≤ T) {x y : Fin n} (h : s(x, y) ∈ op P T) :
    Zt K P T x y ≤ Zt K P t₁ x y +
      (((Ico t₁ T).filter fun t => x ∈ (P t).m).card + ((Ico t₁ T).filter fun t => y ∈ (P t).m).card) *
        (2 / (K.q n : ℝ)) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
    have h1 := ih (op_anti P T.le_succ h)
    have h2 := Zt_succ_le K h
    have h3 : (0 : ℝ) ≤ 2 / K.q n := by positivity
    rw [← insert_Ico_right_eq_Ico_add_one hT, filter_insert, filter_insert]
    have h4 : ∀ v, T ∉ (Ico t₁ T).filter fun t => v ∈ (P t).m := by simp
    by_cases hx : x ∈ (P T).m <;> by_cases hy : y ∈ (P T).m <;>
      simp only [hx, hy, ite_true, ite_false, or_true, or_false, card_insert_of_notMem (h4 _),
        Nat.cast_add, Nat.cast_one] at h2 ⊢ <;> linarith

/-- The claims of step (4) in one turn: many partners of `v` have a large `Z` before Maker's move. -/
theorem strTurn_claims {t : ℕ} (hs : StrTurn K Z P t) (hpre : (P t).pre ⊆ (op P t).erase (P t).m) {v y : Fin n}
    (hv : v ∈ (P t).m) (ho : s(v, y) ∈ op P (t + 1)) (hZ : 1 - 3 / 4 * K.δ ≤ Zt K P (t + 1) v y) :
    ∃ C ⊆ Nb (P t).pre v, K.ρ * K.q n / 20 ≤ C.card ∧
      ∀ z ∈ C, s(v, z) ∈ op P t ∧ 1 - 3 / 4 * K.δ - 2 / K.q n ≤ Zt K P t v z := by
  obtain ⟨O, h1, h2, h3⟩ := hs.big
  rcases h3 v hv with h4 | ⟨C, h4, h5, h6⟩
  · exact absurd (hZ.trans (Zg_mono K _ h1 v y)) (not_le.2 (h4 y ho))
  · refine ⟨C, h4.trans inter_subset_left, h6, fun z hz => ?_⟩
    have h7 := hpre (mem_Nb.1 (mem_inter.1 (h4 hz)).1)
    have h8 := (mem_erase.1 h7).2
    refine ⟨h8, ?_⟩
    have h9 := (h5 z hz).trans (Zg_mono K _ (h2.trans (erase_subset _ _)) v z)
    rw [redAt_succ] at h9
    have := h9.trans (Zg_insert_le K _ _ (ne_of_mem_op h8) (mem_erase.1 h7).1.symm)
    unfold Zt
    linarith

/-- If `x` is played in `δ q / 16` turns while `Z(x,y)` is large, there are many partners of `x`. -/
theorem many_large_aux (hn : 0 < n) (hB : Basic K P T) (hs : ∀ t < T, StrTurn K Z P t) {x y : Fin n} {t₁ : ℕ}
    (ho : s(x, y) ∈ op P T) (hZ : ∀ t ≤ T, t₁ < t → 1 - 3 / 4 * K.δ ≤ Zt K P t x y)
    (hc : K.δ * K.q n / 16 ≤ ((Ico t₁ T).filter fun t => x ∈ (P t).m).card) :
    ∃ x, (Ot P T x).Nonempty ∧ ∃ Y : Finset (Fin n), K.δ * K.ρ / 160 * n ≤ Y.card ∧
      ∀ y ∈ Y, ∃ t ≤ T, s(x, y) ∈ op P t ∧ 1 - 3 / 4 * K.δ - 2 / K.q n ≤ Zt K P t x y := by
  classical
  set I := (Ico t₁ T).filter fun t => x ∈ (P t).m with hI
  have hmem : ∀ t ∈ I, t₁ ≤ t ∧ t < T ∧ x ∈ (P t).m := fun t ht => by
    simpa [hI, and_assoc] using ht
  have hC : ∀ t, ∃ C : Finset (Fin n), t ∈ I → C ⊆ Nb (P t).pre x ∧ K.ρ * K.q n / 20 ≤ C.card ∧
      ∀ z ∈ C, s(x, z) ∈ op P t ∧ 1 - 3 / 4 * K.δ - 2 / K.q n ≤ Zt K P t x z := by
    intro t
    by_cases ht : t ∈ I
    · obtain ⟨h1, h2, h3⟩ := hmem t ht
      obtain ⟨C, h4, h5⟩ := strTurn_claims (hs t h2) (hB.turn t h2).pre_sub h3 (op_anti P (Nat.succ_le_iff.2 h2) ho)
        (hZ (t + 1) h2 (Nat.lt_succ_iff.2 h1))
      exact ⟨C, fun _ => ⟨h4, h5⟩⟩
    · exact ⟨∅, fun h => absurd h ht⟩
  choose C hC using hC
  refine ⟨x, ⟨y, mem_Nb.2 ho⟩, I.biUnion C, ?_, fun z hz => ?_⟩
  · have hdis : (I : Set ℕ).PairwiseDisjoint C := by
      have key : ∀ s ∈ I, ∀ t ∈ I, s < t → Disjoint (C s) (C t) := by
        intro s hs' t ht hst
        rw [disjoint_left]
        intro z hz hz'
        have h1 := mem_Nb.1 ((hC s hs').1 hz)
        have h2 := op_anti P (Nat.succ_le_iff.2 hst) ((hC t ht).2.2 z hz').1
        refine not_mem_cl_of_op h2 ?_
        rw [(hB.turn s (hmem s hs').2.1).cl_eq]
        exact mem_union_left _ h1
      intro s hs' t ht hst
      rcases lt_or_gt_of_ne hst with h | h
      · exact key s hs' t ht h
      · exact (key t ht s hs' h).symm
    rw [card_biUnion hdis, Nat.cast_sum]
    have h1 : (I.card : ℝ) * (K.ρ * K.q n / 20) ≤ ∑ t ∈ I, ((C t).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun t ht => (hC t ht).2.1
    refine le_trans ?_ h1
    have hq : (2 : ℝ) * n ≤ (K.q n : ℝ) ^ 2 := by
      have h2 : √(K.β * n) ≤ K.q n := Nat.le_ceil _
      have h3 := K.β_gt
      calc (2 : ℝ) * n ≤ K.β * n := by gcongr
        _ = √(K.β * n) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ _ := by gcongr
    have hρ := K.ρ_pos
    have hδ := K.δ_pos
    calc K.δ * K.ρ / 160 * n = K.δ * K.ρ / 320 * (2 * n) := by ring
      _ ≤ K.δ * K.ρ / 320 * (K.q n : ℝ) ^ 2 := by gcongr
      _ = K.δ * K.q n / 16 * (K.ρ * K.q n / 20) := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨t, ht, hz⟩ := mem_biUnion.1 hz
    exact ⟨t, (hmem t ht).2.1.le, (hC t ht).2.2 z hz⟩

theorem Sc_comm (red O : Finset (Pr n)) (x y : Fin n) : Sc red O x y = Sc red O y x := add_comm _ _

theorem Zt_comm (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : Zt K P t x y = Zt K P t y x := by
  unfold Zt Zg
  rw [Sc_comm, max_comm]

/-- The conclusion of `part2/finite.tex` for one vertex: many partners `y` of `x` had a large `Z` at some time. This
uses step (4) of the strategy. -/
theorem many_large_of_pos (hn : 0 < n) (hB : Basic K P T) (hs : ∀ t < T, StrTurn K Z P t) (hS : ¬ Small K P T) :
    ∃ x, (Ot P T x).Nonempty ∧ ∃ Y : Finset (Fin n), K.δ * K.ρ / 160 * n ≤ Y.card ∧
      ∀ y ∈ Y, ∃ t ≤ T, s(x, y) ∈ op P t ∧ 1 - 3 / 4 * K.δ - 2 / K.q n ≤ Zt K P t x y := by
  unfold Small at hS
  push Not at hS
  obtain ⟨x, y, ho, hZ⟩ := hS
  have hδ := K.δ_pos
  have hδ' := K.δ_le
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast q_pos K hn
  -- `t₁` is the last time with a small value.
  classical
  set A := (range (T + 1)).filter fun t => Zt K P t x y < 1 - 3 / 4 * K.δ with hA
  have hA0 : A.Nonempty := ⟨0, by
    rw [hA, mem_filter, mem_range]
    exact ⟨T.succ_pos, by linarith [Zt_zero K P x y]⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 (A.max'_mem hA0)
  set t₁ := A.max' hA0
  have h3 : t₁ ≤ T := Nat.lt_succ_iff.1 (mem_range.1 h1)
  have h4 : ∀ t ≤ T, t₁ < t → 1 - 3 / 4 * K.δ ≤ Zt K P t x y := fun t ht htt => by
    by_contra! h
    exact absurd (A.le_max' t (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_iff.2 ht), h⟩)) (not_le.2 htt)
  have h5 := Zt_le_add K h3 ho
  set a := ((Ico t₁ T).filter fun t => x ∈ (P t).m).card with ha
  set b := ((Ico t₁ T).filter fun t => y ∈ (P t).m).card with hb
  have h6 : K.δ / 4 * K.q n < (a + b) * 2 := by
    have : K.δ / 4 < (a + b) * 2 / K.q n := by rw [← mul_div_assoc] at h5; linarith
    rwa [lt_div_iff₀ hq] at this
  rcases le_total b a with h | h
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    exact many_large_aux hn hB hs ho h4 (by rw [← ha]; linarith)
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    refine many_large_aux hn hB hs (x := y) (y := x) (Sym2.eq_swap ▸ ho) (fun t ht htt => ?_) (by rw [← hb]; linarith)
    rw [Zt_comm]
    exact h4 t ht htt

end TriangleGame.EndPart
