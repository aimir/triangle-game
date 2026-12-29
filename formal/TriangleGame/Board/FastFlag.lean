module

public import TriangleGame.Board.FastAux

/-!
# Few vertices are flagged, and their pairs are closed within a window
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-! ### The number of flagged vertices -/

/-- If the sum of `f` over `X` is at most `ε n²` and `f > ξ n` on `X`, then `X` is small. -/
private theorem card_le_of_sum {X : Finset (Fin n)} {ε ξ : ℝ} (hξ : 0 < ξ) (hn : 0 < n) {f : Fin n → ℝ}
    (h1 : ∀ x ∈ X, ξ * n ≤ f x) (h2 : ∑ x ∈ X, f x ≤ ε * n ^ 2) : (X.card : ℝ) ≤ ε / ξ * n := by
  have h3 := (card_nsmul_le_sum X f _ h1).trans h2
  rw [nsmul_eq_mul] at h3
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hξ]
  refine le_of_mul_le_mul_right ?_ hn'
  linarith

/-- (F1): Lemma `l:rep` for each fixed `y`, summed over `y`. -/
theorem fast_flag_card1 {K : Cst} {ε ξ : ℝ} {P : Course (Pr n)} {T s : ℕ} (hξ : 0 < ξ) (hn : 0 < n)
    (h : NbhOk K ε P T) (hs : s ≤ T) {X : Finset (Fin n)}
    (hX : ∀ x ∈ X, ∃ t : Fin n → ℕ, (∀ y, t y ≤ s) ∧ ξ * n < ∑ y,
      |((Nt P (t y) x ∩ Ot P (t y) y).card : ℝ) / K.q n - (∑ k ∈ Ot P (t y) y, Dt K P (t y) x k) / n|) :
    (X.card : ℝ) ≤ ε / ξ * n := by
  classical
  choose! t ht1 ht2 using hX
  refine card_le_of_sum hξ hn (fun x hx => (ht2 x hx).le) ?_
  rw [sum_comm]
  -- the time at which `xk` is closed
  let r : Fin n → Fin n → ℕ := fun y k => ((range (T + 1)).filter fun t => s(y, k) ∈ op P t).card
  have hr : ∀ y k t, t ≤ T → (t < r y k ↔ s(y, k) ∈ op P t) := by
    intro y k t ht
    constructor
    · intro h1
      by_contra h2
      have h3 : ((range (T + 1)).filter fun t => s(y, k) ∈ op P t) ⊆ range t := by
        intro u hu
        refine mem_range.2 (lt_of_not_ge fun h4 => h2 (fast_op_anti P h4 (mem_filter.1 hu).2))
      have := card_le_card h3
      rw [card_range] at this
      exact absurd h1 (not_lt.2 this)
    · intro h1
      have h3 : range (t + 1) ⊆ (range (T + 1)).filter fun t => s(y, k) ∈ op P t := by
        intro u hu
        have hu := mem_range.1 hu
        exact mem_filter.2 ⟨mem_range.2 (by omega), fast_op_anti P (by omega) h1⟩
      have := card_le_card h3
      rw [card_range] at this
      exact this
  have key : ∀ y : Fin n, ∑ x ∈ X, |((Nt P (t x y) x ∩ Ot P (t x y) y).card : ℝ) / K.q n -
      (∑ k ∈ Ot P (t x y) y, Dt K P (t x y) x k) / n| ≤ ε * n := by
    intro y
    have h1 := h (r y) (fun _ _ => 1) (fun _ => monotone_const) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
      (fun x => min (t x y) T) (fun x => min (t x y) T) (fun _ => min_le_right _ _) fun _ => min_le_right _ _
    refine le_trans ?_ h1
    refine (sum_le_sum fun x hx => le_of_eq ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ => abs_nonneg _)
    have h2 : t x y ≤ T := (ht1 x hx y).trans hs
    have h3 : (univ.filter fun k => t x y < r y k) = Ot P (t x y) y := by
      ext k
      rw [fast_mem_Ot, ← hr y k _ h2]; simp
    have h4 : (Nt P (t x y) x).filter (fun k => t x y < r y k) = Nt P (t x y) x ∩ Ot P (t x y) y := by
      ext k
      rw [mem_filter, mem_inter, fast_mem_Ot, ← hr y k _ h2]
    simp only [min_eq_left h2, h3, h4, mul_one, sum_const, nsmul_eq_mul]
  calc _ ≤ ∑ _y : Fin n, ε * n := sum_le_sum fun y _ => key y
    _ = ε * n ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- (F2), free claims: the bulk statement for the set of the vertices with a negative balance. -/
theorem fast_flag_card2 {K : Cst} {R : ℕ} {ε ξ : ℝ} {P : Course (Pr n)} {T s : ℕ} (hξ : 0 < ξ) (hn : 0 < n)
    (h : BulkOk K R ε P T) (hs : s ≤ T) {X Y : Finset (Fin n)} {i j : ℕ}
    (hX : ∀ x ∈ X, DelF K R P s Y x i j < -ξ) : (X.card : ℝ) ≤ ε / ξ * n := by
  refine card_le_of_sum (f := fun x => -DelF K R P s Y x i j * n) hξ hn (fun x hx => ?_) ?_
  · exact mul_le_mul_of_nonneg_right (by linarith [hX x hx]) (Nat.cast_nonneg n)
  · rw [← sum_mul, sum_neg_distrib]
    have := (neg_le_abs _).trans (h X Y s hs i j).1
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- (F2), threats. -/
theorem fast_flag_card2' {K : Cst} {R : ℕ} {ε ξ : ℝ} {P : Course (Pr n)} {T s : ℕ} (hξ : 0 < ξ) (hn : 0 < n)
    (h : BulkOk K R ε P T) (hs : s ≤ T) {X Y : Finset (Fin n)} {i : ℕ}
    (hX : ∀ x ∈ X, DelA K R P s Y x i < -ξ) : (X.card : ℝ) ≤ ε / ξ * n := by
  refine card_le_of_sum (f := fun x => -DelA K R P s Y x i * n) hξ hn (fun x hx => ?_) ?_
  · exact mul_le_mul_of_nonneg_right (by linarith [hX x hx]) (Nat.cast_nonneg n)
  · rw [← sum_mul, sum_neg_distrib]
    have := (neg_le_abs _).trans (h X Y s hs i 0).2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- (F3): Proposition `p:pair` with the times at which the number is large. -/
theorem fast_flag_card3 {K : Cst} {ε ξ : ℝ} {P : Course (Pr n)} {T s : ℕ} (hξ : 0 < ξ) (hn : 0 < n)
    (h : PairOk K ε P T) (hs : s ≤ T) {X Y : Finset (Fin n)}
    (hX : ∀ x ∈ X, ∃ t ≤ s, Y.card + ξ * n < ∑ y ∈ Y ∩ Ot P t x, Wt K P t x y) :
    (X.card : ℝ) ≤ ε / ξ * n := by
  choose! t ht1 ht2 using hX
  have h1 := h X Y (fun x => min (t x) T) fun _ => min_le_right _ _
  have h2 : ∑ x ∈ X, ∑ y ∈ Y ∩ Ot P (min (t x) T) x, Wt K P (min (t x) T) x y =
      ∑ x ∈ X, ∑ y ∈ Y ∩ Ot P (t x) x, Wt K P (t x) x y :=
    sum_congr rfl fun x hx => by rw [min_eq_left ((ht1 x hx).trans hs)]
  rw [h2] at h1
  refine card_le_of_sum (f := fun x => ∑ y ∈ Y ∩ Ot P (t x) x, Wt K P (t x) x y - Y.card) hξ hn
    (fun x hx => by linarith [ht2 x hx]) ?_
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

open Classical in
/-- The vertices that are flagged at the checkpoint `s`. -/
noncomputable def fastFlagged (K : Cst) (Z : Str) (P : Course (Pr n)) (s : ℕ) : Finset (Fin n) :=
  univ.filter fun x => ¬ Clean K Z P s x

private theorem card_biUnion_le' {κ : Type*} (I : Finset κ) (X : κ → Finset (Fin n)) {c : ℝ}
    (h : ∀ i ∈ I, ((X i).card : ℝ) ≤ c) [DecidableEq (Fin n)] : ((I.biUnion X).card : ℝ) ≤ I.card * c := by
  calc ((I.biUnion X).card : ℝ) ≤ ∑ i ∈ I, ((X i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ I.card * c := by rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ h

/-- The number of flagged vertices is at most a constant times `ε n / ξ`. -/
theorem fast_flagged_card {K : Cst} {Z : Str} {ε : ℝ} {P : Course (Pr n)} {T s : ℕ} (hn : 0 < n) (hs : s ≤ T)
    (h1 : NbhOk K ε P T) (h2 : BulkOk K Z.R ε P T) (h3 : PairOk K ε P T) :
    ((fastFlagged K Z P s).card : ℝ) ≤
      (1 + (Z.M * (Z.N K * Z.N K) : ℕ) + (Z.M * Z.N K : ℕ) + Z.M) * (ε / Z.ξ * n) := by
  classical
  have hξ := Z.ξ_pos
  let X1 : Finset (Fin n) := univ.filter fun x => ∃ t : Fin n → ℕ, (∀ y, t y ≤ s) ∧ Z.ξ * n < ∑ y,
    |((Nt P (t y) x ∩ Ot P (t y) y).card : ℝ) / K.q n - (∑ k ∈ Ot P (t y) y, Dt K P (t y) x k) / n|
  let X2 : Fin Z.M × ℕ × ℕ → Finset (Fin n) := fun a =>
    univ.filter fun x => DelF K Z.R P s (clsSet K Z P s a.1) x a.2.1 a.2.2 < -Z.ξ
  let X2' : Fin Z.M × ℕ → Finset (Fin n) := fun a =>
    univ.filter fun x => DelA K Z.R P s (clsSet K Z P s a.1) x a.2 < -Z.ξ
  let X3 : Fin Z.M → Finset (Fin n) := fun J => univ.filter fun x => ∃ t ≤ s,
    (clsSet K Z P s J).card + Z.ξ * n < ∑ y ∈ clsSet K Z P s J ∩ Ot P t x, Wt K P t x y
  let I2 := (univ : Finset (Fin Z.M)) ×ˢ Icc 1 (Z.N K) ×ˢ Icc 1 (Z.N K)
  let I2' := (univ : Finset (Fin Z.M)) ×ˢ Icc 1 (Z.N K)
  have hsub : fastFlagged K Z P s ⊆ ((X1 ∪ I2.biUnion X2) ∪ I2'.biUnion X2') ∪ univ.biUnion X3 := by
    intro x hx
    by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨⟨⟨n1, n2⟩, n2'⟩, n3⟩ := hno
    refine (mem_filter.1 hx).2 ⟨?_, ?_, ?_⟩
    · intro t ht
      by_contra h
      exact n1 (mem_filter.2 ⟨mem_univ _, t, ht, not_le.1 h⟩)
    · intro J i hi j hj
      constructor
      · by_contra h
        exact n2 (mem_biUnion.2 ⟨(J, i, j), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨hi, hj⟩⟩,
          mem_filter.2 ⟨mem_univ _, not_le.1 h⟩⟩)
      · by_contra h
        exact n2' (mem_biUnion.2 ⟨(J, i), mem_product.2 ⟨mem_univ _, hi⟩,
          mem_filter.2 ⟨mem_univ _, not_le.1 h⟩⟩)
    · intro J t ht
      by_contra h
      exact n3 (mem_biUnion.2 ⟨J, mem_univ _, mem_filter.2 ⟨mem_univ _, t, ht, not_le.1 h⟩⟩)
  have c1 : (X1.card : ℝ) ≤ ε / Z.ξ * n := fast_flag_card1 hξ hn h1 hs fun x hx => (mem_filter.1 hx).2
  have c2 : ((I2.biUnion X2).card : ℝ) ≤ I2.card * (ε / Z.ξ * n) :=
    card_biUnion_le' _ _ fun a _ => fast_flag_card2 hξ hn h2 hs fun x hx => (mem_filter.1 hx).2
  have c2' : ((I2'.biUnion X2').card : ℝ) ≤ I2'.card * (ε / Z.ξ * n) :=
    card_biUnion_le' _ _ fun a _ => fast_flag_card2' hξ hn h2 hs fun x hx => (mem_filter.1 hx).2
  have c3 : (((univ : Finset (Fin Z.M)).biUnion X3).card : ℝ) ≤
      (univ : Finset (Fin Z.M)).card * (ε / Z.ξ * n) :=
    card_biUnion_le' _ _ fun a _ => fast_flag_card3 hξ hn h3 hs fun x hx => (mem_filter.1 hx).2
  have e2 : I2.card = Z.M * (Z.N K * Z.N K) := by simp [I2]
  have e2' : I2'.card = Z.M * Z.N K := by simp [I2']
  rw [e2] at c2
  rw [e2'] at c2'
  rw [card_univ, Fintype.card_fin] at c3
  have h4 : ((fastFlagged K Z P s).card : ℝ) ≤ X1.card + (I2.biUnion X2).card + (I2'.biUnion X2').card +
      ((univ : Finset (Fin Z.M)).biUnion X3).card := by
    have a1 := card_le_card hsub
    have a2 := card_union_le ((X1 ∪ I2.biUnion X2) ∪ I2'.biUnion X2') (univ.biUnion X3)
    have a3 := card_union_le (X1 ∪ I2.biUnion X2) (I2'.biUnion X2')
    have a4 := card_union_le X1 (I2.biUnion X2)
    exact_mod_cast (by omega : (fastFlagged K Z P s).card ≤ X1.card + (I2.biUnion X2).card +
      (I2'.biUnion X2').card + ((univ : Finset (Fin Z.M)).biUnion X3).card)
  calc _ ≤ _ := h4
    _ ≤ _ := add_le_add (add_le_add (add_le_add c1 c2) c2') c3
    _ = _ := by ring

/-! ### Step (5) of the strategy -/

/-- Either all pairs at flagged vertices are closed before the next checkpoint, or in every turn of the window
`ρ q / 8` of them are claimed. -/
theorem fast_flag_kill {K : Cst} {Z : Str} {P : Course (Pr n)} {T w : ℕ} (hT : Z.ck K n (w + 1) ≤ T)
    (h1 : ∀ t < T, TurnOk K P t) (h2 : ∀ t < T, StrTurn K Z P t) :
    (∀ x, ¬ Clean K Z P (Z.ck K n w) x → Ot P (Z.ck K n (w + 1)) x = ∅) ∨
      ((Z.ck K n (w + 1) : ℝ) - Z.ck K n w) * (K.ρ * K.q n / 8) ≤ (fastFlagged K Z P (Z.ck K n w)).card * n := by
  classical
  set a := Z.ck K n w with ha
  set b := Z.ck K n (w + 1) with hb
  have hab : a ≤ b := fast_ck_mono Z K n (Nat.le_succ w)
  by_cases hall : ∃ t ∈ Ico a b, ∀ x y, ¬ Clean K Z P a x → s(x, y) ∉ op P (t + 1)
  · obtain ⟨t, ht, h⟩ := hall
    left
    intro x hx
    refine eq_empty_iff_forall_notMem.2 fun y hy => h x y hx ?_
    exact fast_op_anti P (by have := (mem_Ico.1 ht).2; omega) (fast_mem_Ot.1 hy)
  · right
    push Not at hall
    let G : ℕ → Finset (Pr n) := fun t => (P t).pre.filter fun e => ∃ x ∈ e, ¬ Clean K Z P a x
    have hG : ∀ t ∈ Ico a b, K.ρ * K.q n / 8 ≤ (G t).card := by
      intro t ht
      obtain ⟨h3, h4⟩ := mem_Ico.1 ht
      rcases (h2 t (by omega)).kill w h3 h4 with h | h
      · obtain ⟨x, y, hx, hy⟩ := hall t ht
        exact absurd hy (h x y hx)
      · convert h
    have hdis : (Ico a b : Set ℕ).PairwiseDisjoint G := by
      intro s hs t ht hne
      have hs := mem_Ico.1 (mem_coe.1 hs)
      have ht := mem_Ico.1 (mem_coe.1 ht)
      exact (fast_pre_disjoint h1 (by omega) (by omega) hne).mono (filter_subset _ _) (filter_subset _ _)
    have hsub : (Ico a b).biUnion G ⊆ (fastFlagged K Z P a ×ˢ univ).image fun p => s(p.1, p.2) := by
      intro e he
      obtain ⟨t, _, he⟩ := mem_biUnion.1 he
      obtain ⟨_, x, hx, hc⟩ := mem_filter.1 he
      obtain ⟨y, rfl⟩ := hx
      exact mem_image.2 ⟨(x, y), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hc⟩, mem_univ _⟩, rfl⟩
    have h5 : ((Ico a b).biUnion G).card ≤ (fastFlagged K Z P a).card * n := by
      refine (card_le_card hsub).trans (card_image_le.trans ?_)
      rw [card_product, card_univ, Fintype.card_fin]
    calc ((b : ℝ) - a) * (K.ρ * K.q n / 8) = (Ico a b).card • (K.ρ * K.q n / 8) := by
          rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
      _ ≤ ∑ t ∈ Ico a b, ((G t).card : ℝ) := card_nsmul_le_sum _ _ _ hG
      _ = ((Ico a b).biUnion G).card := by
          rw [card_biUnion (by simpa using hdis)]; push_cast; rfl
      _ ≤ _ := by exact_mod_cast h5

end TriangleGame
