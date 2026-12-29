module

public import TriangleGame.Board.StratTurn

/-!
# The answer obeys the rules of the strategy
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-! ### Threats -/

/-- The number of threats of the pair `xy` is at most `q S(x,y)`. -/
theorem strat_threats_card (red O : Finset (Pr n)) (x y : Fin n) :
    (threats red O s(x, y)).card ≤ Sc red O x y := by
  classical
  refine (card_le_card (t := (Nb red y ∩ Nb O x).image (fun z => s(x, z)) ∪
    (Nb red x ∩ Nb O y).image (fun z => s(y, z))) fun e' he' => ?_).trans ?_
  · obtain ⟨hO, a, b, z, he, rfl, hr⟩ := mem_filter.1 he'
    simp only [mem_union, mem_image, mem_inter, Nb, mem_filter, mem_univ, true_and]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 he
    · exact Or.inl ⟨z, ⟨hr, hO⟩, rfl⟩
    · exact Or.inr ⟨z, ⟨hr, hO⟩, rfl⟩
  · refine (card_union_le _ _).trans ?_
    rw [Sc, add_comm]
    exact Nat.add_le_add card_image_le card_image_le

/-- Maker's own pair is not a threat, because Maker has no loops. -/
theorem strat_notMem_threats {P : Course (Pr n)} {t : ℕ} (h : ∀ s < t, ¬ (P s).m.IsDiag) (O : Finset (Pr n))
    (e : Pr n) : e ∉ threats (redAt P t) O e := by
  intro he
  obtain ⟨-, a, b, z, rfl, h2, hr⟩ := mem_filter.1 he
  obtain rfl := Sym2.congr_right.1 h2
  obtain ⟨s, hs, hs'⟩ := mem_image.1 hr
  exact h s (mem_range.1 hs) (by rw [hs']; exact Sym2.mk_isDiag_iff.2 rfl)

theorem strat_not_isDiag {P : Course (Pr n)} {t : ℕ} (h : (P t).m ∈ op P t) : ¬ (P t).m.IsDiag := by
  have := (mem_sdiff.1 h).1
  rw [SimpleGraph.mem_edgeFinset] at this
  exact SimpleGraph.not_isDiag_of_mem_edgeSet _ this

/-- If no open pair has a large `Z`, then there are at least `η q` free claims. -/
theorem strat_thr_le {K : Cst} {P : Course (Pr n)} {t : ℕ} (hq : 0 < K.q n) (hS : Small K P t)
    (hm : (P t).m ∈ op P t) : ((thr P t).card : ℝ) ≤ (1 - K.η) * K.q n := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, (P t).m = s(x, y) := by
    induction h : (P t).m using Sym2.ind with
    | _ x y => exact ⟨x, y, rfl⟩
  rw [hxy] at hm
  have h1 := hS x y hm
  have hq' : (0 : ℝ) < K.q n := by exact_mod_cast hq
  have h2 : ((thr P t).card : ℝ) ≤ Sc (redAt P t) (op P t) x y := by
    rw [thr, hxy]; exact_mod_cast strat_threats_card _ _ x y
  refine h2.trans ((div_le_iff₀ hq').1 ?_)
  have hδ := K.δ_pos
  rw [Zt, Zg] at h1
  set a : ℝ := (Nb (redAt P t) x).card / K.q n with ha
  set b : ℝ := (Nb (redAt P t) y).card / K.q n with hb
  by_cases ha' : 1 / 4 ≤ a
  · have := K.hb_ge a ha'
    have := le_max_left (K.hb a) (K.hb b)
    linarith
  by_cases hb' : 1 / 4 ≤ b
  · have := K.hb_ge b hb'
    have := le_max_right (K.hb a) (K.hb b)
    linarith
  have h3 : (Sc (redAt P t) (op P t) x y : ℝ) / K.q n ≤ a + b := by
    rw [ha, hb, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hq'.le
    have : Sc (redAt P t) (op P t) x y ≤ (Nb (redAt P t) x).card + (Nb (redAt P t) y).card :=
      Nat.add_le_add (card_le_card inter_subset_left) (card_le_card inter_subset_left)
    exact_mod_cast this
  have := K.η_le
  push Not at ha' hb'
  linarith

/-! ### The rules -/

open Classical in
/-- What a choice of `k` pairs at `v` gives. -/
theorem strat_grab_row {O pre : Finset (Pr n)} {v : Fin n} {p : Fin n → Prop} {k : ℕ}
    (h : stratGrab (O.filter fun e' => ∃ z, e' = s(v, z) ∧ p z) k ⊆ pre) :
    (∀ z, s(v, z) ∈ O → p z → s(v, z) ∈ pre) ∨
      ∃ C ⊆ Nb pre v ∩ Nb O v, (∀ z ∈ C, p z) ∧ k ≤ C.card := by
  set S := O.filter fun e' => ∃ z, e' = s(v, z) ∧ p z with hS
  obtain h1 | h1 := stratGrab_or S k
  · left
    intro z hz hp
    rw [h1] at h
    exact h (mem_filter.2 ⟨hz, z, rfl, hp⟩)
  · right
    refine ⟨univ.filter fun z => s(v, z) ∈ stratGrab S k, fun z hz => ?_, fun z hz => ?_, ?_⟩
    · have hz := (mem_filter.1 hz).2
      simp only [mem_inter, Nb, mem_filter, mem_univ, true_and]
      exact ⟨h hz, (mem_filter.1 (stratGrab_sub S k hz)).1⟩
    · have hz := (mem_filter.1 hz).2
      obtain ⟨-, z', h2, h3⟩ := mem_filter.1 (stratGrab_sub S k hz)
      rwa [Sym2.congr_right.1 h2]
    · refine h1.ge.trans ((card_le_card fun e' he' => ?_).trans (card_image_le (f := fun z => s(v, z))))
      obtain ⟨-, z, rfl, -⟩ := mem_filter.1 (stratGrab_sub S k he')
      exact mem_image.2 ⟨z, mem_filter.2 ⟨mem_univ _, he'⟩, rfl⟩

variable {K : Cst} {Z : Str} {rule : Course (Pr n) → ℕ → Finset (Pr n) → ℕ → Finset (Pr n)}
  {P : Course (Pr n)} {t : ℕ}

/-- The answer `stratResp` obeys the steps (1)-(6) if there are at most `q` threats, and the free claims are chosen
by the rule as long as a pair stays open. -/
theorem strat_rules (hr1 : ∀ P t O f, rule P t O f ⊆ O) (hr2 : ∀ P t O f, f ≤ O.card → (rule P t O f).card = f)
    (hc : StrictMono fun w => Z.ck K n w)
    (hnum : 6 * (⌈K.ρ * K.q n / 20⌉₊ : ℝ) + ⌈K.ρ * K.q n / 8⌉₊ ≤ K.ρ / 2 * K.q n)
    (hP : P t = stratResp K Z rule P t (P t).m) (hm : (P t).m ∈ op P t)
    (hd : ∀ s < t, ¬ (P s).m.IsDiag) (hq : (thr P t).card ≤ K.q n) :
    TurnOk K P t ∧ StrTurn K Z P t ∧ ((op P (t + 1)).Nonempty →
      (P t).free = rule P t ((op P t).erase (P t).m \ thr P t) (P t).free.card) := by
  classical
  set fast : ℕ → Fin n → Fin n → Prop := fun w => IsFast K Z (Function.update P t ⟨(P t).m, ∅, ∅, ∅⟩) w t with hfast
  set dirty : ℕ → Fin n → Prop := fun w x => Z.ck K n w ≤ t ∧ ¬ Clean K Z P (Z.ck K n w) x with hdirty
  have hT : stratThr (op P t) (redAt P t) (P t).m = thr P t := erase_eq_of_notMem (strat_notMem_threats hd _ _)
  have hF : (P t).free = stratFree K (rule P t) (op P t) (redAt P t) (P t).m := congrArg Turn.free hP
  have hPre : (P t).pre = stratPre K Z (rule P t) (op P t) (redAt P t) fast dirty t (P t).m :=
    congrArg Turn.pre hP
  have hCl : (P t).cl = (P t).pre ∪ six K P t := by
    have h1 := congrArg Turn.cl hP
    simp only [stratResp, stratTurn] at h1
    rw [← hfast, ← hdirty, ← hPre] at h1
    rw [h1, six, redAt_succ]
    rfl
  have hq' := hq
  rw [← hT] at hq'
  -- the parts of `pre`
  have hsubT : thr P t ⊆ (P t).pre := by
    rw [hPre, ← hT]; exact subset_union_left.trans subset_union_left
  have hsubF : (P t).free ⊆ (P t).pre := by
    rw [hPre, hF]; exact subset_union_right.trans subset_union_left
  have hsub3 : stratFast K Z (op P t) fast t (P t).m ⊆ (P t).pre := by
    rw [hPre]; exact (subset_union_left.trans subset_union_left).trans subset_union_right
  have hsub4 : stratBig K (op P t) (redAt P t) (P t).m ⊆ (P t).pre := by
    rw [hPre]; exact (subset_union_right.trans subset_union_left).trans subset_union_right
  have hsub5 : stratKill K Z (op P t) dirty t (P t).m ⊆ (P t).pre := by
    rw [hPre]; exact subset_union_right.trans subset_union_right
  have hpreO : (P t).pre ⊆ (op P t).erase (P t).m := by
    rw [hPre]; exact stratPre_sub K Z _ _ fast dirty t _ (hr1 P t)
  have hFs := stratFree_sub K (op P t) (redAt P t) (P t).m (hr1 P t)
  rw [← hF, hT] at hFs
  have hFc := stratFree_card K (op P t) (redAt P t) (P t).m (hr2 P t) hq'
  rw [← hF, hT] at hFc
  have hFo := stratFree_or K (op P t) (redAt P t) (P t).m (hr2 P t) hq'
  rw [← hF, hT] at hFo
  -- pairs that stay open
  have hopen : ∀ e' ∈ op P (t + 1), e' ∈ (op P t).erase (P t).m ∧ e' ∉ (P t).pre := by
    intro e' he'
    rw [strat_op_succ, hCl] at he'
    simp only [mem_sdiff, mem_insert, mem_union, not_or] at he'
    exact ⟨mem_erase.2 ⟨he'.2.1, he'.1⟩, he'.2.2.1⟩
  have hFo' : (op P (t + 1)).Nonempty → (P t).free.card + (thr P t).card = K.q n ∧
      (P t).free = rule P t ((op P t).erase (P t).m \ thr P t) (P t).free.card := by
    rintro ⟨e', he'⟩
    refine hFo.resolve_right fun h => ?_
    obtain ⟨h1, h2⟩ := hopen e' he'
    exact h2 (union_subset hsubT hsubF (h h1))
  refine ⟨⟨hm, hpreO, hsubT, ?_, hFc, fun h => (hFo' h).1, ?_, hCl⟩, ⟨?_, ?_, ?_⟩, fun h => (hFo' h).2⟩
  · exact subset_sdiff.2 ⟨hsubF, (subset_sdiff.1 hFs).2⟩
  · have h1 : (P t).pre.card ≤ K.q n + (2 * (2 * ⌈K.ρ * K.q n / 20⌉₊) + 2 * ⌈K.ρ * K.q n / 20⌉₊ +
        1 * ⌈K.ρ * K.q n / 8⌉₊) := by
      rw [hPre]
      refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_)
        ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)))
      · rw [← hF, hT]; omega
      · exact stratFast_card K Z _ _ _ _ hc
      · exact stratBig_card K _ _ _
      · exact stratKill_card K Z _ _ _ _ hc
    have h2 : ((P t).pre.card : ℝ) ≤ K.q n + (2 * (2 * ⌈K.ρ * K.q n / 20⌉₊) + 2 * ⌈K.ρ * K.q n / 20⌉₊ +
        1 * ⌈K.ρ * K.q n / 8⌉₊) := by exact_mod_cast h1
    linarith
  · -- step (3)
    intro w hw1 hw2 v hv
    have hfw : fast w = IsFast K Z P w t := by
      refine strat_isFast K Z fun s hs => ?_
      obtain hs | rfl := (Nat.lt_succ_iff.1 hs).lt_or_eq
      · rw [Function.update_of_ne hs.ne]
      · rw [Function.update_self]
    have hw : w ∈ (range (t + 1)).filter fun w => Z.ck K n w ≤ t ∧ t < Z.ck K n (w + 2) :=
      mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_iff.2 ((hc.le_apply (x := w)).trans hw1)), hw1, hw2⟩
    have h1 : stratGrab (((op P t).erase (P t).m).filter fun e' => ∃ z, e' = s(v, z) ∧ fast w v z)
        ⌈K.ρ * K.q n / 20⌉₊ ⊆ (P t).pre := by
      refine Subset.trans ?_ hsub3
      intro e' he'
      exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩, mem_biUnion.2 ⟨w, hw, he'⟩⟩
    rw [hfw] at h1
    obtain h2 | ⟨C, hC1, hC2, hC3⟩ := strat_grab_row h1
    · left
      intro z hz hz'
      exact (hopen _ hz).2 (h2 z (hopen _ hz).1 hz')
    · right
      exact ⟨C, hC1.trans inter_subset_left, hC2, (Nat.le_ceil _).trans (by exact_mod_cast hC3)⟩
  · -- step (4)
    refine ⟨(op P t).erase (P t).m, fun e' he' => (hopen e' he').1, subset_rfl, fun v hv => ?_⟩
    have h1 : stratGrab (((op P t).erase (P t).m).filter fun e' => ∃ y, e' = s(v, y) ∧
        1 - 3 / 4 * K.δ ≤ Zg K (redAt P (t + 1)) ((op P t).erase (P t).m) v y)
        ⌈K.ρ * K.q n / 20⌉₊ ⊆ (P t).pre := by
      refine Subset.trans ?_ hsub4
      intro e' he'
      rw [redAt_succ] at he'
      exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩, he'⟩
    obtain h2 | ⟨C, hC1, hC2, hC3⟩ := strat_grab_row h1
    · left
      intro z hz
      by_contra! hz'
      exact (hopen _ hz).2 (h2 z (hopen _ hz).1 hz')
    · right
      exact ⟨C, hC1, hC2, (Nat.le_ceil _).trans (by exact_mod_cast hC3)⟩
  · -- step (5)
    intro w hw1 hw2
    have hw : w ∈ (range (t + 1)).filter fun w => Z.ck K n w ≤ t ∧ t < Z.ck K n (w + 1) :=
      mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_iff.2 ((hc.le_apply (x := w)).trans hw1)), hw1, hw2⟩
    set S := ((op P t).erase (P t).m).filter fun e' => ∃ x ∈ e', dirty w x with hS
    have h1 : stratGrab S ⌈K.ρ * K.q n / 8⌉₊ ⊆ (P t).pre := by
      refine Subset.trans ?_ hsub5
      intro e' he'
      refine mem_biUnion.2 ⟨w, hw, ?_⟩
      convert he'
    obtain h2 | h2 := stratGrab_or S ⌈K.ρ * K.q n / 8⌉₊
    · left
      intro x y hx hxy
      rw [h2] at h1
      exact (hopen _ hxy).2 (h1 (mem_filter.2 ⟨(hopen _ hxy).1, x, Sym2.mem_mk_left x y, hw1, hx⟩))
    · right
      refine (Nat.le_ceil _).trans ?_
      rw [← h2]
      refine Nat.cast_le.2 (card_le_card fun e' he' => mem_filter.2 ⟨h1 he', ?_⟩)
      obtain ⟨-, x, hx, -, hx'⟩ := mem_filter.1 (stratGrab_sub S _ he')
      exact ⟨x, hx, hx'⟩

/-! ### Large numbers -/

theorem strat_q_sq (K : Cst) (n : ℕ) : K.β * n ≤ (K.q n : ℝ) ^ 2 := by
  have hβ := K.β_gt
  have h0 : 0 ≤ K.β * n := by positivity
  calc K.β * n = √(K.β * n) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2

theorem strat_q_tendsto (K : Cst) : Filter.Tendsto (fun n : ℕ => (K.q n : ℝ)) Filter.atTop Filter.atTop := by
  have hβ : 0 < K.β := by linarith [K.β_gt]
  refine Filter.tendsto_atTop_mono (fun n => Nat.le_ceil (√(K.β * n))) ?_
  exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hβ)

/-- What the strategy needs from a large `n`. -/
theorem strat_large (K : Cst) (Z : Str) : ∃ N₀, ∀ n ≥ N₀, 0 < n ∧ 0 < K.q n ∧ 40 ≤ jn n ∧
    (StrictMono fun w => Z.ck K n w) ∧
    6 * (⌈K.ρ * K.q n / 20⌉₊ : ℝ) + ⌈K.ρ * K.q n / 8⌉₊ ≤ K.ρ / 2 * K.q n := by
  have hρ := K.ρ_pos
  have hν := Z.ν_pos
  have e1 : ∀ᶠ n : ℕ in Filter.atTop, (40 : ℝ) ≤ Real.log (Real.log n) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 40
  have e2 : ∀ᶠ n : ℕ in Filter.atTop, max 1 (100 / K.ρ) ≤ (K.q n : ℝ) :=
    (strat_q_tendsto K).eventually_ge_atTop _
  have e3 : ∀ᶠ n : ℕ in Filter.atTop, max 1 (1 / Z.ν) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N₀, hN⟩ := Filter.eventually_atTop.1 (e1.and (e2.and e3))
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  have hq1 := (le_max_left _ _).trans h2
  have hq2 := (le_max_right _ _).trans h2
  have hn1 := (le_max_left _ _).trans h3
  have hn2 := (le_max_right _ _).trans h3
  refine ⟨by exact_mod_cast hn1, by exact_mod_cast hq1, ?_, strictMono_nat_of_lt_succ fun w => ?_, ?_⟩
  · have := h1.trans (Nat.le_ceil _)
    rw [jn]; exact_mod_cast this
  · have h4 : 1 ≤ Z.ν * n * K.q n := by
      rw [div_le_iff₀ hν] at hn2
      nlinarith
    have h5 : (0 : ℝ) ≤ w * Z.ν * n * K.q n := by positivity
    rw [Str.ck, Str.ck, Nat.lt_iff_add_one_le, ← Nat.ceil_add_one h5]
    refine Nat.ceil_le_ceil ?_
    push_cast
    nlinarith
  · rw [div_le_iff₀ hρ] at hq2
    have h4 := Nat.ceil_lt_add_one (a := K.ρ * K.q n / 20) (by positivity)
    have h5 := Nat.ceil_lt_add_one (a := K.ρ * K.q n / 8) (by positivity)
    nlinarith

end TriangleGame
