module

public import TriangleGame.Lead.Count

/-!
# Many vertices with a large lead

See section 3 of `BLUEPRINT.md`. The lead of a vertex `v` is `deg red v - deg blue v / q`. No threats are used here.
-/

@[expose] public section

open Finset Erdos778

namespace TriangleGame.Lead

variable {n q : ℕ}

/-! ### A matching -/

/-- The position `p` was reached from `p₀` by `t` turns in which Maker played a matching between `Y` and `U`. -/
structure Matched (q : ℕ) (p₀ : Pos n) (Y U : Finset (Fin n)) (t : ℕ) (p : Pos n) : Prop where
  reach : Reach q p₀ p
  card : p.red.card = p₀.red.card + t
  ex : ∃ Y' ⊆ Y, ∃ U' ⊆ U, Y'.card = t ∧ U'.card = t ∧ (∀ v ∈ Y' ∪ U', deg p.red v = deg p₀.red v + 1) ∧
    ∀ v ∉ Y' ∪ U', deg p.red v = deg p₀.red v

theorem Reach.card_sdiff_le {p p' : Pos n} (h : Reach q p p') {t : ℕ} (ht : p'.red.card ≤ p.red.card + t) :
    (p'.blue \ p.blue).card ≤ q * t := by
  have h1 := h.card
  rw [card_sdiff_of_subset h.blue]
  have h2 : q * p'.red.card ≤ q * p.red.card + q * t := by rw [← mul_add]; exact Nat.mul_le_mul_left _ ht
  omega

/-- If the vertices of `Y` have few pairs, Maker can play a matching between `Y` and `U`. -/
theorem force_matching (p₀ : Pos n) {Y U : Finset (Fin n)} (hYU : Disjoint Y U) (a M : ℕ)
    (ha : ∀ y ∈ Y, deg p₀.blue y + deg p₀.red y ≤ a) (hM : 2 * M * q < (Y.card - M) * (U.card - M - a)) :
    Force q (Matched q p₀ Y U M) p₀ := by
  refine Force.iterate (I := Matched q p₀ Y U) M ?_
    ⟨.refl _, rfl, ∅, empty_subset _, ∅, empty_subset _, rfl, rfl, by simp, by simp⟩
  rintro t ht p ⟨hr, hc, Y', hY', U', hU', hYc, hUc, hd1, hd2⟩
  -- There is an open pair.
  have hex : ∃ y ∈ Y \ Y', ∃ w ∈ U \ U', s(y, w) ∈ p.opn := by
    by_contra! hcon
    have h1 : ∀ y ∈ Y \ Y', U.card - M - a ≤ deg (p.blue \ p₀.blue) y := by
      intro y hy
      have hyY := (mem_sdiff.1 hy).1
      have hyn : y ∉ Y' ∪ U' := by
        rw [mem_union, not_or]
        exact ⟨(mem_sdiff.1 hy).2, fun h => disjoint_left.1 hYU hyY (hU' h)⟩
      have h2 : U \ U' ⊆ (univ.filter fun w => s(y, w) ∈ p.red) ∪ univ.filter fun w => s(y, w) ∈ p.blue := by
        intro w hw
        have h3 := hcon y hy w hw
        have h4 : y ≠ w := fun h => disjoint_left.1 hYU hyY (h ▸ (mem_sdiff.1 hw).1)
        rw [mem_opn] at h3
        simp only [mem_union, mem_filter, mem_univ, true_and]
        tauto
      have h3 : (U \ U').card ≤ deg p.red y + deg p.blue y := (card_le_card h2).trans (card_union_le _ _)
      rw [card_sdiff_of_subset hU', hd2 y hyn, deg_eq_add hr.blue] at h3
      have := ha y hyY
      omega
    have h2 := (card_nsmul_le_sum _ _ _ h1).trans (sum_deg_le _)
    have h3 := hr.card_sdiff_le hc.le
    rw [smul_eq_mul, card_sdiff_of_subset hY'] at h2
    have h4 : (Y.card - M) * (U.card - M - a) ≤ (Y.card - Y'.card) * (U.card - M - a) :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : q * t ≤ q * M := Nat.mul_le_mul_left _ ht.le
    have h6 : 2 * M * q = 2 * (q * M) := by ring
    omega
  obtain ⟨y, hy, w, hw, ho⟩ := hex
  obtain ⟨hyw, hor, -⟩ := mem_opn.1 ho
  rw [mem_sdiff] at hy hw
  have hyU : y ∉ U' := fun h => disjoint_left.1 hYU hy.1 (hU' h)
  have hwY : w ∉ Y' := fun h => disjoint_left.1 hYU (hY' h) hw.1
  refine .move s(y, w) ho fun S _ hS => .done ⟨hr.trans (.play ho hS), by rw [card_red_play ho, hc, add_assoc],
    insert y Y', insert_subset hy.1 hY', insert w U', insert_subset hw.1 hU', by rw [card_insert_of_notMem hy.2, hYc],
    by rw [card_insert_of_notMem hw.2, hUc], ?_, ?_⟩
  · intro v hv
    rw [Pos.play]
    by_cases h1 : v = y
    · subst h1
      rw [deg_insert_left hor, hd2 v (by simp [hy.2, hyU])]
    by_cases h2 : v = w
    · subst h2
      rw [deg_insert_right hor, hd2 v (by simp [hw.2, hwY])]
    rw [deg_insert_of_notMem h1 h2, hd1 v]
    simp only [mem_union, mem_insert, h1, h2, false_or] at hv ⊢
    exact hv
  · intro v hv
    simp only [mem_union, mem_insert, not_or] at hv
    rw [Pos.play, deg_insert_of_notMem hv.1.1 hv.2.1, hd2 v (by simp [hv.1.2, hv.2.2])]

/-- Breaker cannot stop both sides of the matching. -/
theorem Matched.split {p₀ p : Pos n} {Y U : Finset (Fin n)} {M : ℕ} (h : Matched q p₀ Y U M p) (hYU : Disjoint Y U)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) (hq : 0 < q) (hM : 4 * (M : ℝ) ≤ η * q) :
    (∃ O ⊆ U, η * M ≤ O.card ∧ ∀ w ∈ O, deg p.red w = deg p₀.red w + 1 ∧
      (deg p.blue w : ℝ) ≤ deg p₀.blue w + (1 - 2 * η) * q) ∨
    ∃ O ⊆ Y, (M : ℝ) / 2 ≤ O.card ∧ ∀ y ∈ O, deg p.red y = deg p₀.red y + 1 ∧
      (deg p.blue y : ℝ) ≤ deg p₀.blue y + 8 * η * q := by
  obtain ⟨hr, hc, Y', hY', U', hU', hYc, hUc, hd1, -⟩ := h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  set E := p.blue \ p₀.blue with hE
  have hdisj : Disjoint Y' U' := disjoint_of_subset_left hY' (disjoint_of_subset_right hU' hYU)
  -- All claims at the matching.
  have hsum : ∑ y ∈ Y', (deg E y : ℝ) + ∑ w ∈ U', (deg E w : ℝ) ≤ M * q + 4 * M ^ 2 := by
    have h1 := sum_deg_le_card_add (E := E) (Y' ∪ U')
    rw [sum_union hdisj, card_union_of_disjoint hdisj, hYc, hUc] at h1
    have h2 := hr.card_sdiff_le hc.le
    rw [← hE] at h2
    have h3 : ∑ y ∈ Y', deg E y + ∑ w ∈ U', deg E w ≤ M * q + 4 * M ^ 2 := by
      refine h1.trans ?_
      have : (M + M) ^ 2 = 4 * M ^ 2 := by ring
      rw [this, mul_comm M q]
      omega
    exact_mod_cast h3
  have hblue : ∀ v, (deg p.blue v : ℝ) = deg p₀.blue v + deg E v := by
    intro v
    rw [deg_eq_add hr.blue]
    push_cast
    rfl
  have hsplit : ∀ (V : Finset (Fin n)) (t : ℝ), ((V.filter fun v => t < deg E v).card : ℝ) =
      V.card - (V.filter fun v => ¬ t < deg E v).card := by
    intro V t
    have := card_filter_add_card_filter_not (s := V) fun v => t < deg E v
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  by_cases hcase : η * M ≤ ((U'.filter fun w => ¬ (1 - 2 * η) * q < deg E w).card : ℝ)
  · refine Or.inl ⟨_, (filter_subset _ _).trans hU', hcase, fun w hw => ?_⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 hw
    refine ⟨hd1 w (mem_union_right _ h1), ?_⟩
    rw [hblue]
    linarith
  · right
    refine ⟨Y'.filter fun y => ¬ 8 * η * q < deg E y, (filter_subset _ _).trans hY', ?_, fun y hy => ?_⟩
    · have h1 := card_filter_lt_mul_le U' (deg E) ((1 - 2 * η) * q)
      have h2 := card_filter_lt_mul_le Y' (deg E) (8 * η * q)
      rw [hsplit, hUc] at h1
      rw [hsplit, hYc] at h2
      rw [not_le] at hcase
      set o := ((U'.filter fun w => ¬ (1 - 2 * η) * q < deg E w).card : ℝ)
      set o' := ((Y'.filter fun y => ¬ 8 * η * q < deg E y).card : ℝ)
      have h3 : (1 - η) * M * ((1 - 2 * η) * q) ≤ (M - o) * ((1 - 2 * η) * q) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hq'.le)
      have h4 : (M : ℝ) * (4 * M) ≤ M * (η * q) := mul_le_mul_of_nonneg_left hM hM0
      have h5 : (M - o') * (8 * η * q) ≤ M / 2 * (8 * η * q) := by
        nlinarith [mul_nonneg (mul_nonneg hM0 hq'.le) (sq_nonneg η)]
      have := le_of_mul_le_mul_right h5 (by positivity)
      linarith
    · obtain ⟨h1, h2⟩ := mem_filter.1 hy
      refine ⟨hd1 y (mem_union_left _ h1), ?_⟩
      rw [hblue]
      linarith

/-! ### The induction -/

/-- A constant share of `q` vertices has lead at least `b`. -/
def Rich (q : ℕ) (b μ : ℝ) (p : Pos n) : Prop :=
  ∃ O : Finset (Fin n), μ * q ≤ O.card ∧ ∀ v ∈ O, b * q + deg p.blue v ≤ q * deg p.red v

/-- A constant share of `q` vertices outside `X` has at least `i` Maker pairs and at most `κ q` Breaker pairs. -/
def Stage (q i : ℕ) (κ μ : ℝ) (X : Finset (Fin n)) (p : Pos n) : Prop :=
  ∃ O : Finset (Fin n), μ * q ≤ O.card ∧ Disjoint O X ∧ ∀ v ∈ O, i ≤ deg p.red v ∧ (deg p.blue v : ℝ) ≤ κ * q

theorem Rich.mono {b μ μ' : ℝ} {p : Pos n} (h : Rich q b μ p) (hμ : μ' ≤ μ) : Rich q b μ' p := by
  obtain ⟨O, h1, h2⟩ := h
  exact ⟨O, (mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg _)).trans h1, h2⟩

theorem Stage.mono {i : ℕ} {κ μ μ' : ℝ} {X : Finset (Fin n)} {p : Pos n} (h : Stage q i κ μ X p) (hμ : μ' ≤ μ) :
    Stage q i κ μ' X p := by
  obtain ⟨O, h1, h2⟩ := h
  exact ⟨O, (mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg _)).trans h1, h2⟩

/-- The positions in which the induction works: there are few turns yet, and `ε q` more are allowed. -/
structure Ready (q : ℕ) (ε K : ℝ) (D : ℕ) (p : Pos n) (X : Finset (Fin n)) : Prop where
  board : (q : ℝ) ^ 2 ≤ 3 * n
  blue : p.blue.card ≤ q * p.red.card
  red : (p.red.card : ℝ) + ε * q ≤ q / 20
  deg : ∀ v, deg p.red v ≤ D
  avoid : (X.card : ℝ) ≤ K * q

/-- What Maker wants to reach from `p` in at most `ε q` turns. -/
structure Goal (q : ℕ) (b : ℝ) (i : ℕ) (κ ε μ : ℝ) (D : ℕ) (X : Finset (Fin n)) (p p' : Pos n) : Prop where
  red : (p'.red.card : ℝ) ≤ p.red.card + ε * q
  deg : ∀ v, deg p'.red v ≤ D
  reach : Reach q p p'
  out : Rich q b μ p' ∨ Stage q i κ μ X p'

/-- For all large `q` Maker can get many vertices with lead `b`, or many vertices with `i` Maker pairs and few Breaker
pairs. All constants come before `q`, `n` and the position. -/
def Reaches (b : ℝ) (i : ℕ) : Prop :=
  ∀ κ ε K : ℝ, 0 < κ → κ ≤ 1 → 0 < ε → ∀ D : ℕ, ∃ μ > (0 : ℝ), ∃ D' q₀ : ℕ, ∀ q ≥ q₀, ∀ (n : ℕ) (p : Pos n)
    (X : Finset (Fin n)), Ready q ε K D p X → Force q (Goal q b i κ ε μ D' X p) p

/-- There are many vertices without Breaker pairs. -/
theorem exists_fresh {ε K : ℝ} {D : ℕ} (hε : 0 < ε) {p : Pos n} {X : Finset (Fin n)} (h : Ready q ε K D p X)
    (hq : 6 * (K + 1) ≤ q) : ∃ O : Finset (Fin n), O.card = q ∧ Disjoint O X ∧ ∀ v ∈ O, Lead.deg p.blue v = 0 := by
  have h1 : (univ : Finset (Fin n)) ⊆ (univ.filter fun v => v ∉ X ∧ Lead.deg p.blue v = 0) ∪
      (X ∪ univ.filter fun v => (0 : ℝ) < Lead.deg p.blue v) := by
    intro v _
    simp only [mem_union, mem_filter, mem_univ, true_and, Nat.cast_pos]
    have := Nat.eq_zero_or_pos (Lead.deg p.blue v)
    tauto
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : (univ.filter fun v => (0 : ℝ) < Lead.deg p.blue v).card ≤ 2 * p.blue.card := by
    refine le_trans ?_ (sum_deg_le univ)
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
    exact_mod_cast (mem_filter.1 hv).2
  have h4 : (n : ℝ) ≤ (univ.filter fun v => v ∉ X ∧ Lead.deg p.blue v = 0).card + (X.card + 2 * p.blue.card) := by
    exact_mod_cast h2.trans (Nat.add_le_add_left (Nat.add_le_add_left h3 _) _)
  have h5 : (p.blue.card : ℝ) ≤ q * p.red.card := by exact_mod_cast h.blue
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h6 : (p.red.card : ℝ) ≤ q / 20 := by
    have := h.red
    have := mul_nonneg hε.le hq0
    linarith
  have h7 : (q : ℝ) * p.red.card ≤ q * (q / 20) := mul_le_mul_of_nonneg_left h6 hq0
  have h8 : (q : ℝ) ≤ (univ.filter fun v => v ∉ X ∧ Lead.deg p.blue v = 0).card := by
    have := h.board
    have := h.avoid
    nlinarith
  obtain ⟨O, hO, hOc⟩ := exists_subset_card_eq (by exact_mod_cast h8 :
    q ≤ (univ.filter fun v => v ∉ X ∧ Lead.deg p.blue v = 0).card)
  refine ⟨O, hOc, disjoint_left.2 fun v hv => ?_, fun v hv => ?_⟩
  · exact (mem_filter.1 (hO hv)).2.1
  · exact (mem_filter.1 (hO hv)).2.2

theorem reaches_zero (b : ℝ) : Reaches b 0 := by
  intro κ ε K hκ _ hε D
  refine ⟨1, one_pos, D, ⌈6 * (K + 1)⌉₊, fun q hq n p X h => .done ?_⟩
  obtain ⟨O, h1, h2, h3⟩ := exists_fresh hε h (Nat.ceil_le.1 hq)
  refine ⟨by have : 0 ≤ ε * q := by positivity
             linarith, h.deg, .refl _, .inr ⟨O, by rw [one_mul, h1], h2, fun v hv => ⟨Nat.zero_le _, ?_⟩⟩⟩
  rw [h3 v hv, Nat.cast_zero]
  positivity

/-- Maker has a set `U` with lead at least `b - j κ/16`. In each round the lead of a part of `U` grows by `κ/16`, or he gets
the vertices for the next stage. -/
theorem loop {b : ℝ} {i : ℕ} (hR : Reaches b i) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (j : ℕ) :
    ∀ ε K ω : ℝ, 0 < ε → 0 < ω → ∀ D : ℕ, ∃ μ > (0 : ℝ), ∃ D' q₀ : ℕ, ∀ q ≥ q₀, ∀ (n : ℕ) (p : Pos n)
      (X U : Finset (Fin n)), Ready q ε K D p (X ∪ U) → ω * q ≤ U.card →
      (∀ u ∈ U, (b - j * (κ / 16)) * q + deg p.blue u ≤ q * deg p.red u) →
      Force q (Goal q b (i + 1) κ ε μ D' X p) p := by
  induction j with
  | zero =>
    intro ε K ω hε hω D
    refine ⟨ω, hω, D, 0, fun q _ n p X U h hU hl => .done ⟨?_, h.deg, .refl _, .inl ⟨U, hU, ?_⟩⟩⟩
    · have : 0 ≤ ε * q := by positivity
      linarith
    · simpa using hl
  | succ j ih =>
    intro ε K ω hε hω D
    set η := κ / 16 with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 / 16 := by rw [hη]; linarith
    -- The constants.
    obtain ⟨μ₁, hμ₁, D₁, q₁, h₁⟩ := hR (min (κ / 2) (ω / 16)) (min (ε / 3) (η * ω / 4)) K (by positivity)
      ((min_le_left _ _).trans (by linarith)) (by positivity) D
    set κ₁ := min (κ / 2) (ω / 16) with hκ₁
    set ε₁ := min (ε / 3) (η * ω / 4) with hε₁
    have hκ₁a : κ₁ ≤ κ / 2 := min_le_left _ _
    have hκ₁b : κ₁ ≤ ω / 16 := min_le_right _ _
    have hκ₁0 : 0 < κ₁ := by positivity
    have hε₁a : ε₁ ≤ ε / 3 := min_le_left _ _
    have hε₁b : ε₁ ≤ η * ω / 4 := min_le_right _ _
    have hε₁0 : 0 < ε₁ := by positivity
    obtain ⟨θ, hθ0, hθa, hθb, hθc, hθd, hθe⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε / 3 ∧ θ ≤ η / 4 ∧ θ ≤ μ₁ / 2 ∧ θ ≤ ω / 8 ∧
        θ ≤ μ₁ * ω / 32 := by
      refine ⟨min (ε / 3) (min (η / 4) (min (μ₁ / 2) (min (ω / 8) (μ₁ * ω / 32)))), by positivity, ?_, ?_, ?_, ?_, ?_⟩
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨μ₂, hμ₂, D₂, q₂, h₂⟩ := ih (ε / 3) K (η * θ / 2) (by positivity) (by positivity) (D₁ + 1)
    refine ⟨min μ₁ (min μ₂ (θ / 4)), by positivity, max (D₁ + 1) D₂,
      max q₁ (max q₂ (max ⌈2 / θ⌉₊ ⌈16 * D₁ / ω⌉₊)), fun q hq n p X U h hU hl => ?_⟩
    simp only [ge_iff_le, max_le_iff, Nat.ceil_le] at hq
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
    rw [div_le_iff₀ hθ0] at hq3
    rw [div_le_iff₀ hω] at hq4
    have hq0 : (0 : ℝ) < q := by
      by_contra! hcon
      nlinarith
    -- First new vertices `Y` for the stage `i`.
    have hready : Ready q ε₁ K D p (X ∪ U) := by
      refine ⟨h.board, h.blue, ?_, h.deg, h.avoid⟩
      have := h.red
      nlinarith
    refine (h₁ q hq1 n p (X ∪ U) hready).bind fun p₁ hp₁ => ?_
    have hred₁ := hp₁.red
    have hε₁q : ε₁ * q ≤ ε / 3 * q := mul_le_mul_of_nonneg_right hε₁a hq0.le
    obtain hrich | ⟨Y, hYc, hYX, hY⟩ := hp₁.out
    · refine .done ⟨?_, fun v => (hp₁.deg v).trans ((Nat.le_succ _).trans (le_max_left _ _)), hp₁.reach,
        .inl (hrich.mono (min_le_left _ _))⟩
      nlinarith
    rw [disjoint_union_right] at hYX
    -- Most vertices of `U` have lost at most `η`.
    set U₁ := U.filter fun u => ¬ η * q < deg (p₁.blue \ p.blue) u with hU₁
    have hU₁c : ω / 2 * q ≤ U₁.card := by
      have h1 := card_filter_lt_mul_le U (deg (p₁.blue \ p.blue)) (η * q)
      have h2 : ∑ u ∈ U, (deg (p₁.blue \ p.blue) u : ℝ) ≤ 2 * (p₁.blue \ p.blue).card := by
        exact_mod_cast sum_deg_le U
      have h3 : ((p₁.blue \ p.blue).card : ℝ) + p.blue.card = p₁.blue.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hp₁.reach.blue
      have h4 : (p₁.blue.card : ℝ) + q * p.red.card ≤ p.blue.card + q * p₁.red.card := by
        exact_mod_cast hp₁.reach.card
      have h5 : (q : ℝ) * p₁.red.card ≤ q * (p.red.card + ε₁ * q) := mul_le_mul_of_nonneg_left hred₁ hq0.le
      have h6 : ε₁ * (q * q) ≤ η * ω / 4 * (q * q) := mul_le_mul_of_nonneg_right hε₁b (by positivity)
      have h7 : ((U.filter fun u => η * q < deg (p₁.blue \ p.blue) u).card : ℝ) * (η * q) ≤
          ω / 2 * q * (η * q) := by nlinarith
      have h8 := le_of_mul_le_mul_right h7 (by positivity)
      have h9 : ((U.filter fun u => η * q < deg (p₁.blue \ p.blue) u).card : ℝ) + U₁.card = U.card := by
        exact_mod_cast card_filter_add_card_filter_not _
      linarith
    have hU₁l : ∀ u ∈ U₁, (b - j * η - 2 * η) * q + deg p₁.blue u ≤ q * deg p₁.red u := by
      intro u hu
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      have h3 := hl u h1
      have h4 : (q : ℝ) * deg p.red u ≤ q * deg p₁.red u :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast deg_mono hp₁.reach.red) hq0.le
      have h5 : (deg p₁.blue u : ℝ) = deg p.blue u + deg (p₁.blue \ p.blue) u := by
        exact_mod_cast deg_eq_add hp₁.reach.blue
      push_cast at h3
      rw [h5]
      linarith
    -- The matching.
    set M := ⌊θ * q⌋₊ with hM
    have hM1 : (M : ℝ) ≤ θ * q := Nat.floor_le (by positivity)
    have hM2 : θ / 2 * q ≤ M := by
      have := Nat.lt_floor_add_one (θ * q)
      rw [← hM] at this
      linarith
    have hYU : Disjoint Y U₁ := disjoint_of_subset_right (filter_subset _ _) hYX.2
    refine (force_matching (q := q) p₁ hYU (⌊κ₁ * q⌋₊ + D₁) M (fun y hy => ?_) ?_).bind fun p₂ hp₂ => ?_
    · exact Nat.add_le_add (Nat.le_floor (hY y hy).2) (hp₁.deg y)
    · have h1 : (⌊κ₁ * q⌋₊ : ℝ) ≤ κ₁ * q := Nat.floor_le (by positivity)
      have h2 : κ₁ * q ≤ ω / 16 * q := mul_le_mul_of_nonneg_right hκ₁b hq0.le
      have h3 : θ * q ≤ μ₁ / 2 * q := mul_le_mul_of_nonneg_right hθc hq0.le
      have h4 : θ * q ≤ ω / 8 * q := mul_le_mul_of_nonneg_right hθd hq0.le
      have h5 : θ * q ≤ μ₁ * ω / 32 * q := mul_le_mul_of_nonneg_right hθe hq0.le
      have h6 : μ₁ / 2 * q ≤ Y.card - M := by linarith
      have h7 : ω / 4 * q ≤ U₁.card - M - (⌊κ₁ * q⌋₊ + D₁) := by linarith
      have h8 : 0 < μ₁ * ω * (q * q) := by positivity
      have h9 : μ₁ / 2 * q * (ω / 4 * q) ≤ (Y.card - M) * (U₁.card - M - (⌊κ₁ * q⌋₊ + D₁)) :=
        mul_le_mul h6 h7 (by positivity) (le_trans (by positivity) h6)
      have h10 : (M : ℝ) * q ≤ μ₁ * ω / 32 * q * q := mul_le_mul_of_nonneg_right (hM1.trans h5) hq0.le
      have h11 : M ≤ Y.card := by
        have : (M : ℝ) ≤ Y.card := by linarith [mul_pos hμ₁ hq0]
        exact_mod_cast this
      have h12 : M + (⌊κ₁ * q⌋₊ + D₁) ≤ U₁.card := by
        have : (M : ℝ) + (⌊κ₁ * q⌋₊ + D₁) ≤ U₁.card := by linarith [mul_pos hω hq0]
        exact_mod_cast this
      have h13 : ((2 * M * q : ℕ) : ℝ) < (((Y.card - M) * (U₁.card - M - (⌊κ₁ * q⌋₊ + D₁)) : ℕ) : ℝ) := by
        rw [Nat.sub_sub]
        push_cast [Nat.cast_sub h11, Nat.cast_sub h12]
        linarith
      exact_mod_cast h13
    have hreach₂ : Reach q p p₂ := hp₁.reach.trans hp₂.reach
    have hred₂ : (p₂.red.card : ℝ) = p₁.red.card + M := by exact_mod_cast hp₂.card
    have hdeg₂ : ∀ v, deg p₂.red v ≤ D₁ + 1 := by
      obtain ⟨Y', -, U', -, -, -, h1, h2⟩ := hp₂.ex
      intro v
      by_cases hv : v ∈ Y' ∪ U'
      · rw [h1 v hv]
        exact Nat.succ_le_succ (hp₁.deg v)
      · rw [h2 v hv]
        exact (hp₁.deg v).trans (Nat.le_succ _)
    have hθq : θ * q ≤ ε / 3 * q := mul_le_mul_of_nonneg_right hθa hq0.le
    obtain ⟨O, hO, hOc, hOl⟩ | ⟨O, hO, hOc, hOl⟩ := hp₂.split hYU hη0 hη1 (by exact_mod_cast hq0) (by nlinarith)
    · -- The lead of `O ⊆ U` has grown.
      have hOU : O ⊆ U := hO.trans (filter_subset _ _)
      have hready₂ : Ready q (ε / 3) K (D₁ + 1) p₂ (X ∪ O) := by
        refine ⟨h.board, ?_, ?_, hdeg₂, ?_⟩
        · have := hreach₂.card
          have := h.blue
          omega
        · have := h.red
          linarith
        · refine le_trans ?_ h.avoid
          exact_mod_cast card_le_card (union_subset_union_right hOU)
      refine (h₂ q hq2 n p₂ X O hready₂ ?_ fun u hu => ?_).mono fun p₃ hp₃ => ?_
      · have : η * (θ / 2 * q) ≤ η * M := mul_le_mul_of_nonneg_left hM2 hη0.le
        linarith
      · obtain ⟨h1, h2⟩ := hOl u hu
        have h3 := hU₁l u (hO hu)
        rw [h1]
        push_cast
        linarith
      · refine ⟨?_, fun v => (hp₃.deg v).trans (le_max_right _ _), hreach₂.trans hp₃.reach, ?_⟩
        · have := hp₃.red
          linarith
        · have h1 : min μ₁ (min μ₂ (θ / 4)) ≤ μ₂ := (min_le_right _ _).trans (min_le_left _ _)
          exact hp₃.out.imp (fun h => h.mono h1) fun h => h.mono h1
    · -- The next stage.
      refine .done ⟨by linarith, fun v => (hdeg₂ v).trans (le_max_left _ _), hreach₂,
        .inr ⟨O, ?_, disjoint_of_subset_left hO hYX.1, fun v hv => ?_⟩⟩
      · have h1 : min μ₁ (min μ₂ (θ / 4)) ≤ θ / 4 := (min_le_right _ _).trans (min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_right h1 hq0.le
        linarith
      · obtain ⟨h1, h2⟩ := hOl v hv
        obtain ⟨h3, h4⟩ := hY v (hO hv)
        refine ⟨by omega, ?_⟩
        have h5 : κ₁ * q ≤ κ / 2 * q := mul_le_mul_of_nonneg_right hκ₁a hq0.le
        have h6 : 8 * η * q = κ / 2 * q := by rw [hη]; ring
        linarith

theorem reaches_succ {b : ℝ} {i : ℕ} (hR : Reaches b i) : Reaches b (i + 1) := by
  intro κ ε K hκ hκ1 hε D
  obtain ⟨μ, hμ, D', q₀, h⟩ := loop hR hκ hκ1 ⌈b / (κ / 16)⌉₊ ε (K + 1) 1 hε one_pos D
  refine ⟨μ, hμ, D', max q₀ ⌈6 * (K + 1)⌉₊, fun q hq n p X hp => ?_⟩
  rw [ge_iff_le, max_le_iff, Nat.ceil_le] at hq
  obtain ⟨U, hUc, -, hU⟩ := exists_fresh hε hp hq.2
  refine h q hq.1 n p X U ⟨hp.board, hp.blue, hp.red, hp.deg, ?_⟩ (by rw [one_mul, hUc]) fun u hu => ?_
  · have h1 : ((X ∪ U).card : ℝ) ≤ X.card + U.card := by exact_mod_cast card_union_le _ _
    have := hp.avoid
    rw [hUc] at h1
    linarith
  · have h1 : b ≤ ⌈b / (κ / 16)⌉₊ * (κ / 16) := by
      rw [← div_le_iff₀ (by positivity)]
      exact Nat.le_ceil _
    rw [hU u hu, Nat.cast_zero, add_zero]
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans (by positivity)

theorem reaches (b : ℝ) (i : ℕ) : Reaches b i := by
  induction i with
  | zero => exact reaches_zero b
  | succ i ih => exact reaches_succ ih

/-- From the empty board Maker can get many vertices with lead `b` in at most `q/20` turns, and no vertex has more than a
constant number of his pairs. -/
theorem exists_leads (b : ℝ) : ∃ μ > (0 : ℝ), ∃ D q₀ : ℕ, ∀ q ≥ q₀, ∀ n : ℕ, (q : ℝ) ^ 2 ≤ 3 * n →
    Force q (fun p => (p.red.card : ℝ) ≤ q / 20 ∧ (∀ v, deg p.red v ≤ D) ∧ Reach q (Pos.start n) p ∧ Rich q b μ p)
      (Pos.start n) := by
  obtain ⟨μ, hμ, D, q₀, h⟩ := reaches b ⌈b + 1⌉₊ 1 (1 / 20) 0 one_pos le_rfl (by norm_num) 0
  refine ⟨μ, hμ, D, q₀, fun q hq n hn => (h q hq n (Pos.start n) ∅ ?_).mono fun p hp => ?_⟩
  · refine ⟨hn, by simp [Pos.start], ?_, fun v => by simp [Pos.start, deg], by simp⟩
    simp only [Pos.start, card_empty, Nat.cast_zero]
    linarith
  · refine ⟨?_, hp.deg, hp.reach, ?_⟩
    · have := hp.red
      simp only [Pos.start, card_empty, Nat.cast_zero] at this
      linarith
    · obtain h1 | ⟨O, h1, -, h2⟩ := hp.out
      · exact h1
      · refine ⟨O, h1, fun v hv => ?_⟩
        obtain ⟨h3, h4⟩ := h2 v hv
        have h5 : b + 1 ≤ deg p.red v := Nat.ceil_le.1 h3
        have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) q)
        linarith

end TriangleGame.Lead
