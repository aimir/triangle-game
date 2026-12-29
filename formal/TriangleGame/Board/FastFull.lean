module

public import TriangleGame.Board.FastAux

/-!
# Fast partners: the proof of Lemma `B:fast`
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

theorem fast_isFast {K : Cst} {Z : Str} {P : Course (Pr n)} {w t : ℕ} {v z : Fin n} : IsFast K Z P w t v z ↔
    (Z.σ * K.q n ≤ plays P (Z.ck K n w) (t + 1) v ∧ Z.σ * K.q n ≤ plays P (Z.ck K n w) (t + 1) z) ∧
      (Z.θ * K.q n ≤ plays P (Z.ck K n w) (t + 1) v ∨ Z.θ * K.q n ≤ plays P (Z.ck K n w) (t + 1) z) := by
  unfold IsFast
  push_cast
  rw [le_min_iff, le_max_iff]

open Classical in
/-- The full plays at `v` in the turns `Z.ck K n w, …, b - 1`: after the turn there is still an open fast pair at
`v`. -/
noncomputable def fastFull (K : Cst) (Z : Str) (P : Course (Pr n)) (w b : ℕ) (v : Fin n) : Finset ℕ :=
  (Ico (Z.ck K n w) b).filter fun t => v ∈ (P t).m ∧ ∃ z, s(v, z) ∈ op P (t + 1) ∧ IsFast K Z P w t v z

/-- The bound for the number of full plays, before the numbers are put in. -/
theorem fast_fullPlays_card (K : Cst) (Z : Str) (P : Course (Pr n)) (T w b : ℕ) (hbT : b ≤ T)
    (hbw : b ≤ Z.ck K n (w + 2)) (hT : ∀ t < T, TurnOk K P t) (hS : ∀ t < T, StrTurn K Z P t) (v : Fin n) :
    ((fastFull K Z P w b v).card : ℝ) * (K.ρ * K.q n / 20) * (Z.σ * K.q n) ≤ 2 * ((b - Z.ck K n w : ℕ) : ℝ) := by
  classical
  set L := fastFull K Z P w b v with hL
  have hmem : ∀ t ∈ L, (Z.ck K n w ≤ t ∧ t < b) ∧ v ∈ (P t).m ∧ ∃ z, s(v, z) ∈ op P (t + 1) ∧
      IsFast K Z P w t v z := fun t ht => by simpa [hL, fastFull] using ht
  have hC : ∀ t ∈ L, ∃ C ⊆ Nb (P t).pre v, (∀ z ∈ C, IsFast K Z P w t v z) ∧ K.ρ * K.q n / 20 ≤ C.card := by
    intro t ht
    obtain ⟨⟨h1, h2⟩, h3, z, h4, h5⟩ := hmem t ht
    rcases (hS t (by omega)).fast w h1 (by omega) v h3 with h | h
    · exact absurd h5 (h z h4)
    · exact h
  choose! C hC1 hC2 hC3 using hC
  have hdis : (L : Set ℕ).PairwiseDisjoint C := by
    intro s hs t ht hne
    have h1 := hmem s hs
    have h2 := hmem t ht
    refine disjoint_left.2 fun z hz1 hz2 => ?_
    have h3 : s(v, z) ∈ (P s).pre := by simpa [Nb] using hC1 s hs hz1
    have h4 : s(v, z) ∈ (P t).pre := by simpa [Nb] using hC1 t ht hz2
    exact disjoint_left.1 (fast_pre_disjoint hT (by omega) (by omega) hne) h3 h4
  have hσ : 0 ≤ Z.σ * K.q n := by have := Z.ν_pos; unfold Str.σ; positivity
  have h1 : ∀ z ∈ L.biUnion C, Z.σ * K.q n ≤ plays P (Z.ck K n w) b z := by
    intro z hz
    obtain ⟨t, ht, hz⟩ := mem_biUnion.1 hz
    have h2 := (fast_isFast.1 (hC2 t ht z hz)).1.2
    refine h2.trans ?_
    exact_mod_cast fast_plays_mono P (by have := (hmem t ht).1.2; omega) z
  calc (L.card : ℝ) * (K.ρ * K.q n / 20) * (Z.σ * K.q n)
      ≤ (∑ t ∈ L, ((C t).card : ℝ)) * (Z.σ * K.q n) := by
        refine mul_le_mul_of_nonneg_right ?_ hσ
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ hC3
    _ = ((L.biUnion C).card : ℝ) * (Z.σ * K.q n) := by rw [card_biUnion hdis]; push_cast; rfl
    _ ≤ ∑ z ∈ L.biUnion C, (plays P (Z.ck K n w) b z : ℝ) := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ h1
    _ ≤ ∑ z, (plays P (Z.ck K n w) b z : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    _ ≤ _ := by exact_mod_cast fast_sum_plays P (Z.ck K n w) b

/-- The combinatorial part of the proof: if there are at most `θ q` full plays at every vertex, then the late plays
`xk` with a fast `k` can be counted by the full plays at `x`. -/
theorem fast_count (K : Cst) (Z : Str) (P : Course (Pr n)) (T w b : ℕ) (hbT : b ≤ T)
    (hT : ∀ t < T, TurnOk K P t) (hσ : 0 < Z.σ * K.q n) (hσθ : Z.σ * K.q n ≤ Z.θ * K.q n)
    (hE : ∀ v, ((fastFull K Z P w b v).card : ℝ) ≤ Z.θ * K.q n) (x : Fin n) :
    (((Ico (Z.ck K n w) b).filter fun s =>
      ∃ k, (P s).m = s(x, k) ∧ 2 * Z.θ * K.q n < plays P (Z.ck K n w) s k).card : ℝ) ≤
      (Z.σ * K.q n + 1) + (fastFull K Z P w b x).card := by
  classical
  set a := Z.ck K n w with ha
  set A := (Ico a b).filter fun s => ∃ k, (P s).m = s(x, k) ∧ 2 * Z.θ * K.q n < plays P a s k with hA
  set L := (Ico a b).filter fun t => x ∈ (P t).m ∧ (plays P a (t + 1) x : ℝ) < Z.σ * K.q n + 1 with hL
  -- the plays with a slow `x` are few, the others follow a full play at `x`
  have key : ∀ s ∈ A \ L, ∃ v ∈ fastFull K Z P w b x, v < s ∧ ∀ t, v < t → t < s → x ∉ (P t).m := by
    intro s hs
    obtain ⟨hsA, hsL⟩ := mem_sdiff.1 hs
    obtain ⟨hs1, k, hk, hk2⟩ := mem_filter.1 hsA
    obtain ⟨has, hsb⟩ := mem_Ico.1 hs1
    have hxs : x ∈ (P s).m := by rw [hk]; exact Sym2.mem_mk_left x k
    have hx1 : Z.σ * K.q n ≤ plays P a s x := by
      by_contra hlt
      refine hsL (mem_filter.2 ⟨hs1, hxs, ?_⟩)
      have h1 : (plays P a (s + 1) x : ℝ) ≤ plays P a s x + 1 := by exact_mod_cast fast_plays_succ_le P a s x
      linarith [not_le.1 hlt]
    have hopen : ∀ t < s, s(x, k) ∈ op P (t + 1) := fun t ht =>
      fast_op_anti P (by omega) (hk ▸ (hT s (by omega)).maker_mem)
    -- the last play at `x` before `s`
    have hne : ((Ico a s).filter fun t => x ∈ (P t).m).Nonempty := by
      refine card_pos.1 ?_
      have : (0 : ℝ) < plays P a s x := hσ.trans_le hx1
      exact_mod_cast this
    set v := ((Ico a s).filter fun t => x ∈ (P t).m).max' hne with hv
    have hv1 := mem_filter.1 (max'_mem _ hne)
    rw [← hv, mem_Ico] at hv1
    obtain ⟨⟨hav, hvs⟩, hxv⟩ := hv1
    have hlast : ∀ t, v < t → t < s → x ∉ (P t).m := by
      intro t h1 h2 h3
      have := le_max' ((Ico a s).filter fun t => x ∈ (P t).m) t
        (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, h2⟩, h3⟩)
      omega
    have hxv2 : Z.σ * K.q n ≤ plays P a (v + 1) x := by
      have h1 : plays P (v + 1) s x = 0 := by
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun t ht => ?_)
        have := mem_Ico.1 ht
        exact hlast t (by omega) this.2
      have h2 := fast_plays_add P (a := a) (b := v + 1) (c := s) (by omega) (by omega) x
      rw [h1, add_zero] at h2
      rw [h2]; exact hx1
    refine ⟨v, ?_, hvs, hlast⟩
    by_contra hnf
    -- otherwise `k` was played often after `v`, and all these plays were full
    have hkv : (plays P a (v + 1) k : ℝ) < Z.θ * K.q n := by
      by_contra hge
      have hge := not_lt.1 hge
      refine hnf (mem_filter.2 ⟨mem_Ico.2 ⟨hav, by omega⟩, hxv, k, hopen v hvs, ?_⟩)
      exact fast_isFast.2 ⟨⟨hxv2, hσθ.trans hge⟩, Or.inr hge⟩
    have hsub : ((Ico a s).filter fun t => k ∈ (P t).m) ⊆
        ((Ico a s).filter fun t => k ∈ (P t).m ∧ (plays P a (t + 1) k : ℝ) < Z.θ * K.q n) ∪
          fastFull K Z P w b k := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
      obtain ⟨hat, hts⟩ := mem_Ico.1 ht1
      by_cases h : (plays P a (t + 1) k : ℝ) < Z.θ * K.q n
      · exact mem_union_left _ (mem_filter.2 ⟨ht1, ht2, h⟩)
      · have h := not_lt.1 h
        have hvt : v + 1 ≤ t + 1 := by
          by_contra hlt
          have : (plays P a (t + 1) k : ℝ) ≤ plays P a (v + 1) k := by
            exact_mod_cast fast_plays_mono P (by omega) k
          linarith
        have hx3 : Z.σ * K.q n ≤ plays P a (t + 1) x :=
          hxv2.trans (by exact_mod_cast fast_plays_mono P hvt x)
        refine mem_union_right _ (mem_filter.2 ⟨mem_Ico.2 ⟨hat, by omega⟩, ht2, x, ?_, ?_⟩)
        · rw [Sym2.eq_swap]; exact hopen t hts
        · exact fast_isFast.2 ⟨⟨hσθ.trans h, hx3⟩, Or.inl h⟩
    have h1 : (plays P a s k : ℝ) ≤ Z.θ * K.q n + Z.θ * K.q n := by
      refine le_trans ?_ (add_le_add (fast_low P a s k (hσ.le.trans hσθ)) (hE k))
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith
  have h2 : (A \ L).card ≤ (fastFull K Z P w b x).card := by
    choose! f hf1 hf2 hf3 using key
    refine card_le_card_of_injOn f hf1 ?_
    have hx : ∀ s ∈ A \ L, x ∈ (P s).m := by
      intro s hs
      obtain ⟨_, k, hk, _⟩ := mem_filter.1 (mem_sdiff.1 hs).1
      rw [hk]; exact Sym2.mem_mk_left x k
    intro s hs t ht hst
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hf3 t ht s (hst ▸ hf2 s hs) h (hx s hs)
    · exact hf3 s hs t (hst ▸ hf2 t ht) h (hx t ht)
  calc (A.card : ℝ) ≤ L.card + (A \ L).card := by
        exact_mod_cast (card_le_card (fun s hs => by
          by_cases h : s ∈ L
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_sdiff.2 ⟨hs, h⟩) : A ⊆ L ∪ (A \ L))).trans (card_union_le _ _)
    _ ≤ _ := add_le_add (fast_low P a b x (by linarith)) (by exact_mod_cast h2)

end TriangleGame
