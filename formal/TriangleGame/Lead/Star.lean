module

public import TriangleGame.Lead.Count

/-!
# The star

Maker plays only at the vertex `x`. A potential shows that he always has an open pair at `x`; see section 2 of
`BLUEPRINT.md`.
-/

@[expose] public section

open Finset Erdos778

namespace TriangleGame.Lead

variable {n q : ℕ}

/-! ### The weight `α` -/

/-- The weight of a blue pair between a possible new leaf and an old one. -/
noncomputable def wt (m u : ℝ) : ℝ := 4 / m * (1 + u / (m + |u|))

theorem wt_nonneg {m : ℝ} (hm : 0 < m) (u : ℝ) : 0 ≤ wt m u := by
  have h1 : 0 < m + |u| := by positivity
  have h2 : -1 ≤ u / (m + |u|) := by
    rw [le_div_iff₀ h1]
    linarith [neg_abs_le u]
  exact mul_nonneg (by positivity) (by linarith)

theorem wt_le {m : ℝ} (hm : 0 < m) (u : ℝ) : wt m u ≤ 8 / m := by
  have h1 : 0 < m + |u| := by positivity
  have h2 : u / (m + |u|) ≤ 1 := by
    rw [div_le_iff₀ h1]
    linarith [le_abs_self u]
  calc wt m u ≤ 4 / m * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 8 / m := by ring

/-- The growth of the weight pays for the average waste of one turn. -/
theorem wt_step {m L : ℝ} (hm : 0 < m) (k : ℤ) (hL : m ^ 2 + m + 1 + (k : ℝ) * (k + 1) / 2 ≤ L) :
    1 ≤ (wt m k - wt m (k - 1)) * L := by
  rcases le_or_gt 1 k with hk | hk
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 0 < m + k := by linarith
    have h2 : 0 < m + (k - 1) := by linarith
    have h3 : wt m k - wt m (k - 1) = 4 / ((m + k) * (m + (k - 1))) := by
      rw [wt, wt, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      field_simp
      ring
    rw [h3, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (m - k), sq_nonneg m]
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 hk
    have h1 : 0 < m + -(k : ℝ) := by linarith
    have h2 : 0 < m + -((k : ℝ) - 1) := by linarith
    have h3 : wt m k - wt m (k - 1) = 4 / ((m + -(k : ℝ)) * (m + -((k : ℝ) - 1))) := by
      rw [wt, wt, abs_of_nonpos hk', abs_of_nonpos (by linarith)]
      field_simp
      ring
    rw [h3, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (m + k + 3 / 2), sq_nonneg m]

/-- The potential does not go down. -/
theorem potential_step {L L' T T' F F' w f g a a' u s : ℝ} (hL : L - u - w + g ≤ L') (hT : T' ≤ T + f + 2 * g)
    (hF : F' ≤ F + 2 * g) (ha' : 0 ≤ a') (ha : a' ≤ 1 / 3) (hs : 1 ≤ (a - a') * L) (hL0 : 0 < L) (hT0 : 0 ≤ T)
    (hF0 : 0 ≤ F) (hg : 0 ≤ g) (hw : (w + a' * f) * L ≤ T + a' * F)
    (h : s ≤ L - u * (u + 1) / 2 - a * T - a ^ 2 / 2 * F) :
    s ≤ L' - (u - 1) * (u - 1 + 1) / 2 - a' * T' - a' ^ 2 / 2 * F' := by
  have hd : 0 < a - a' := by
    by_contra! hcon
    nlinarith
  -- The waste is paid by the growth of the weight.
  have h1 : w + a' * f ≤ (a - a') * T + (a - a') * a' * F := by
    have h2 : (w + a' * f) * L ≤ ((a - a') * T + (a - a') * a' * F) * L := by
      have h3 : T + a' * F ≤ (T + a' * F) * ((a - a') * L) := le_mul_of_one_le_right (by positivity) hs
      calc (w + a' * f) * L ≤ T + a' * F := hw
        _ ≤ (T + a' * F) * ((a - a') * L) := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hL0
  have h4 : (a - a') * a' * F ≤ (a ^ 2 / 2 - a' ^ 2 / 2) * F := by
    refine mul_le_mul_of_nonneg_right ?_ hF0
    nlinarith [mul_pos hd hd]
  have h5 : a' * T' ≤ a' * (T + f + 2 * g) := mul_le_mul_of_nonneg_left hT ha'
  have h6 : a' ^ 2 / 2 * F' ≤ a' ^ 2 / 2 * (F + 2 * g) := mul_le_mul_of_nonneg_left hF (by positivity)
  have h7 : 0 ≤ g * (1 - 2 * a' - a' ^ 2) := mul_nonneg hg (by nlinarith)
  nlinarith

/-! ### The game at `x` -/

/-- The Maker neighbours of `x`. -/
def nbr (p : Pos n) (x : Fin n) : Finset (Fin n) := univ.filter fun v => s(x, v) ∈ p.red

/-- The vertices `y` for which `xy` is open. -/
def rest (p : Pos n) (x : Fin n) : Finset (Fin n) := univ.filter fun y => s(x, y) ∈ p.opn

theorem mem_nbr {p : Pos n} {x v : Fin n} : v ∈ nbr p x ↔ s(x, v) ∈ p.red := by simp [nbr]

theorem mem_rest {p : Pos n} {x y : Fin n} : y ∈ rest p x ↔ x ≠ y ∧ s(x, y) ∉ p.red ∧ s(x, y) ∉ p.blue := by
  simp only [rest, mem_filter, mem_univ, true_and, mem_opn]

theorem card_nbr (p : Pos n) (x : Fin n) : (nbr p x).card = deg p.red x := rfl

/-- There is no threat of Maker. -/
def Calm (p : Pos n) : Prop := ∀ a b c : Fin n, s(a, b) ∈ p.red → s(a, c) ∈ p.red → s(b, c) ∉ p.opn

theorem force_of_not_calm {G : Pos n → Prop} {p : Pos n} (h : ¬ Calm p) : Force q G p := by
  simp only [Calm, not_forall, not_not] at h
  obtain ⟨a, b, c, h1, h2, h3⟩ := h
  exact .threat h1 h2 h3

theorem nbr_play (p : Pos n) (x y : Fin n) (S : Finset (Sym2 (Fin n))) :
    nbr (p.play s(x, y) S) x = insert y (nbr p x) := by
  ext v
  rw [mem_nbr, mem_insert, mem_nbr, Pos.play, mem_insert, Sym2.congr_right]

theorem rest_play (p : Pos n) (x y : Fin n) (S : Finset (Sym2 (Fin n))) :
    rest (p.play s(x, y) S) x ⊆ (rest p x).erase y := by
  intro r hr
  rw [mem_rest, Pos.play, mem_insert, mem_union, Sym2.congr_right] at hr
  rw [mem_erase, mem_rest]
  tauto

/-- The numbers after one turn in which Maker plays `xy` and Breaker answers all threats. -/
theorem star_turn {p : Pos n} {x y : Fin n} (hl : s(x, x) ∉ p.red) (hc : Calm p) (hy : y ∈ rest p x) {S : Finset (Sym2 (Fin n))}
    (hS : S ⊆ boardEdges n \ (insert s(x, y) p.red ∪ p.blue)) (hSq : S.card ≤ q) (hc' : Calm (p.play s(x, y) S)) :
    ∃ g : ℕ,
      (rest p x).card + g + (nbr p x).card ≤
        (rest (p.play s(x, y) S) x).card + q + 1 + ((nbr p x).filter fun v => s(y, v) ∈ p.blue).card ∧
      cross (p.play s(x, y) S).blue (rest (p.play s(x, y) S) x) (nbr (p.play s(x, y) S) x) ≤
        cross p.blue (rest p x) (nbr p x) + ((rest p x).filter fun r => s(y, r) ∈ p.blue).card + 2 * g ∧
      cross (p.play s(x, y) S).blue (rest (p.play s(x, y) S) x) (rest (p.play s(x, y) S) x) ≤
        cross p.blue (rest p x) (rest p x) + 2 * g := by
  set p' := p.play s(x, y) S with hp'
  obtain ⟨hxy, hyr, hyb⟩ := mem_rest.1 hy
  have hred : p'.red = insert s(x, y) p.red := rfl
  have hblue : p'.blue = p.blue ∪ S := rfl
  have hSo : ∀ e ∈ S, e ∉ p.red ∧ e ∉ p.blue ∧ e ≠ s(x, y) := by
    intro e he
    have := hS he
    simp only [mem_sdiff, mem_union, mem_insert] at this
    tauto
  -- The answers to the threats.
  set S1 := ((nbr p x).filter fun v => ¬ s(y, v) ∈ p.blue).image fun v => s(y, v) with hS1
  have hS1sub : S1 ⊆ S := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
    rw [mem_nbr] at hv1
    have hyv : y ≠ v := fun h => hyr (h ▸ hv1)
    have h1 : s(y, v) ∉ p.red := by
      intro h
      refine hc v x y (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) ?_
      exact mem_opn.2 ⟨hxy, hyr, hyb⟩
    have h2 := hc' x y v (by rw [hred]; exact mem_insert_self _ _) (by rw [hred]; exact mem_insert_of_mem hv1)
    rw [mem_opn, hred, hblue, mem_insert, mem_union] at h2
    by_contra h3
    refine h2 ⟨hyv, ?_, by tauto⟩
    rintro (h4 | h4)
    · obtain ⟨h5, -⟩ | ⟨-, h5⟩ := Sym2.eq_iff.1 h4
      · exact hxy h5.symm
      · exact hl (h5 ▸ hv1)
    · exact h1 h4
  have hS1card : S1.card + ((nbr p x).filter fun v => s(y, v) ∈ p.blue).card = (nbr p x).card := by
    rw [hS1, card_image_of_injective _ fun a b h => Sym2.congr_right.1 h, add_comm,
      card_filter_add_card_filter_not]
  -- The claims at `x`.
  set S2 := S.filter fun e => x ∈ e with hS2
  have hdisj : Disjoint S1 S2 := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    have h1 := (mem_filter.1 he').2
    rw [Sym2.mem_iff] at h1
    obtain h1 | h1 := h1
    · exact hxy h1
    · have h2 := mem_nbr.1 (mem_filter.1 hv).1
      rw [← h1] at h2
      exact hl h2
  set S3 := S \ (S1 ∪ S2) with hS3
  have hcard : S1.card + S2.card + S3.card ≤ q := by
    have h1 : S1 ∪ S2 ⊆ S := union_subset hS1sub (filter_subset _ _)
    have h2 := card_sdiff_add_card_eq_card h1
    rw [card_union_of_disjoint hdisj, ← hS3] at h2
    omega
  have hrest : rest p' x ⊆ rest p x := (rest_play p x y S).trans (erase_subset _ _)
  have hnbr : nbr p' x = insert y (nbr p x) := nbr_play p x y S
  -- Between the rest and the neighbours, and inside the rest, there are only other claims.
  have hother : ∀ r ∈ rest p' x, ∀ v, x ≠ v → s(r, v) ∈ S → s(r, v) ∈ S3 := by
    intro r hr v hxv hrv
    rw [mem_rest, hred, hblue, mem_insert, mem_union] at hr
    rw [hS3, mem_sdiff, mem_union, hS2, mem_filter, Sym2.mem_iff]
    refine ⟨hrv, ?_⟩
    rintro (h1 | ⟨-, h1 | h1⟩)
    · obtain ⟨v', hv', h2⟩ := mem_image.1 h1
      have h3 := mem_nbr.1 (mem_filter.1 hv').1
      obtain ⟨h4, -⟩ | ⟨-, h4⟩ := Sym2.eq_iff.1 h2
      · subst h4
        tauto
      · subst h4
        tauto
    · exact hr.1 h1
    · exact hxv h1
  refine ⟨S3.card, ?_, ?_, ?_⟩
  · have h1 : rest p x ⊆ rest p' x ∪ (insert y (univ.filter fun z => s(x, z) ∈ S)) := by
      intro r hr
      rw [mem_rest] at hr
      rw [mem_union, mem_rest, hred, hblue, mem_insert, mem_insert, mem_union, mem_filter, Sym2.congr_right]
      have := mem_univ r
      tauto
    have h2 : (univ.filter fun z => s(x, z) ∈ S).card ≤ S2.card := by
      refine card_le_card_of_injOn (fun z => s(x, z)) (fun z hz => ?_) fun a _ b _ h => Sym2.congr_right.1 h
      rw [mem_coe, mem_filter] at hz
      rw [mem_coe, hS2, mem_filter]
      exact ⟨hz.2, Sym2.mem_mk_left _ _⟩
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 := card_insert_le y (univ.filter fun z => s(x, z) ∈ S)
    omega
  · rw [hnbr, hblue]
    refine cross_union_le.trans (Nat.add_le_add ?_ ?_)
    · refine cross_insert_le.trans (Nat.add_le_add (cross_mono subset_rfl hrest subset_rfl) ?_)
      exact card_le_card (filter_subset_filter _ hrest)
    · refine cross_le_two_mul fun a ha b hb hab => hother a ha b ?_ hab
      rintro rfl
      exact (mem_insert.1 hb).elim hxy fun h => hl (mem_nbr.1 h)
  · rw [hblue]
    refine cross_union_le.trans (Nat.add_le_add (cross_mono subset_rfl hrest hrest) ?_)
    exact cross_le_two_mul fun a ha b hb hab => hother a ha b (mem_rest.1 hb).1 hab

/-- The potential with given numbers. -/
noncomputable def potential (q : ℕ) (m d L T F : ℝ) : ℝ :=
  L - (q + 1 - d) * (q + 1 - d + 1) / 2 - wt m (q + 1 - d) * T - wt m (q + 1 - d) ^ 2 / 2 * F

/-- The potential of a position. -/
noncomputable def pot (q : ℕ) (m : ℝ) (p : Pos n) (x : Fin n) : ℝ :=
  potential q m (nbr p x).card (rest p x).card (cross p.blue (rest p x) (nbr p x)) (cross p.blue (rest p x) (rest p x))

theorem rest_large {m d L T F : ℝ} (hm : 0 < m) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (h : m ^ 2 + m + 1 ≤ potential q m d L T F) :
    m ^ 2 + m + 1 + (q + 1 - d) * (q + 1 - d + 1) / 2 ≤ L ∧ 0 < L := by
  have h1 := mul_nonneg (wt_nonneg hm (q + 1 - d)) hT
  have h2 : 0 ≤ wt m (q + 1 - d) ^ 2 / 2 * F := by positivity
  rw [potential] at h
  have h3 : m ^ 2 + m + 1 + (q + 1 - d) * (q + 1 - d + 1) / 2 ≤ L := by linarith
  exact ⟨h3, by nlinarith [sq_nonneg ((q : ℝ) + 1 - d + 1 / 2)]⟩

/-- As long as the potential is large, Maker wins at `x`. -/
theorem force_of_pot {m : ℝ} (hm : 24 ≤ m) (x : Fin n) (k : ℕ) (p : Pos n) (hk : (rest p x).card ≤ k)
    (hl : s(x, x) ∉ p.red) (h : m ^ 2 + m + 1 ≤ pot q m p x) : Force q (fun _ => False) p := by
  have hm0 : 0 < m := by linarith
  induction k generalizing p with
  | zero =>
    have h1 := (rest_large hm0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h).2
    rw [Nat.le_zero.1 hk] at h1
    simp at h1
  | succ k ih =>
    by_cases hc : Calm p
    swap
    · exact force_of_not_calm hc
    obtain ⟨h1, hL0⟩ := rest_large hm0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h
    rw [pot] at h
    set L : ℝ := ((rest p x).card : ℝ) with hL
    set T : ℝ := (cross p.blue (rest p x) (nbr p x) : ℝ) with hT
    set F : ℝ := (cross p.blue (rest p x) (rest p x) : ℝ) with hF
    have hT0 : 0 ≤ T := Nat.cast_nonneg _
    have hF0 : 0 ≤ F := Nat.cast_nonneg _
    set u : ℝ := (q : ℝ) + 1 - (nbr p x).card with hu
    have hu' : u = ((q + 1 - (nbr p x).card : ℤ) : ℝ) := by push_cast; rfl
    have hstep : 1 ≤ (wt m u - wt m (u - 1)) * L := by
      rw [hu'] at h1 ⊢
      exact wt_step hm0 _ h1
    set a' := wt m (u - 1) with ha'
    have ha0 : 0 ≤ a' := wt_nonneg hm0 _
    have ha1 : a' ≤ 1 / 3 := (wt_le hm0 _).trans (by rw [div_le_iff₀ hm0]; linarith)
    -- Maker's choice.
    have hne : (rest p x).Nonempty := by
      rw [hL] at hL0
      exact card_pos.1 (by exact_mod_cast hL0)
    obtain ⟨y, hy, hw⟩ := exists_le_of_sum_le (s := rest p x) hne
      (f := fun r => (((nbr p x).filter fun v => s(r, v) ∈ p.blue).card : ℝ) +
        a' * ((rest p x).filter fun v => s(r, v) ∈ p.blue).card) (g := fun _ => (T + a' * F) / L) (by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hL0.ne', hT, hF, cross_eq_sum,
          cross_eq_sum]
        push_cast
        rfl)
    rw [le_div_iff₀ hL0] at hw
    refine .move s(x, y) (mem_opn.2 (mem_rest.1 hy)) fun S hS hSq => ?_
    by_cases hc' : Calm (p.play s(x, y) S)
    swap
    · exact force_of_not_calm hc'
    obtain ⟨g, hg1, hg2, hg3⟩ := star_turn hl hc hy hS hSq hc'
    have hyn : y ∉ nbr p x := fun h => (mem_rest.1 hy).2.1 (mem_nbr.1 h)
    have hd' : (q : ℝ) + 1 - ((nbr (p.play s(x, y) S) x).card : ℝ) = u - 1 := by
      rw [nbr_play, card_insert_of_notMem hyn, hu]
      push_cast
      ring
    refine ih _ ?_ ?_ ?_
    · have h2 := card_le_card (rest_play p x y S)
      rw [card_erase_of_mem hy] at h2
      omega
    · rw [Pos.play, mem_insert, not_or, Sym2.congr_right]
      exact ⟨(mem_rest.1 hy).1, hl⟩
    rw [pot, potential, hd']
    refine potential_step (g := g) ?_ ?_ ?_ ha0 ha1 hstep hL0 hT0 hF0 (Nat.cast_nonneg _) hw h
    · have h3 := (Nat.cast_le (α := ℝ)).2 hg1
      push_cast at h3
      rw [hu, hL]
      linarith
    · rw [hT]
      exact_mod_cast hg2
    · rw [hF]
      exact_mod_cast hg3

/-- The star lemma: Maker wins at a vertex `x` with a large lead, if Breaker's other pairs are not too many. -/
theorem star_win {m : ℝ} (hm : 24 ≤ m) (p : Pos n) (x : Fin n) (hl : s(x, x) ∉ p.red) {T F : ℝ}
    (hT : (cross p.blue (rest p x) (nbr p x) : ℝ) ≤ T) (hF : (cross p.blue (rest p x) (rest p x) : ℝ) ≤ F)
    (h : m ^ 2 + m + 1 + 8 / m * T + 32 / m ^ 2 * F + (q + 1 - deg p.red x : ℝ) * (q + 1 - deg p.red x + 1) / 2 + 1 +
      deg p.red x + deg p.blue x ≤ n) : Force q (fun _ => False) p := by
  have hm0 : 0 < m := by linarith
  refine force_of_pot hm x _ p le_rfl hl ?_
  -- The number of the open pairs at `x`.
  have h1 : n ≤ (rest p x).card + 1 + deg p.red x + deg p.blue x := by
    have h2 : (univ : Finset (Fin n)) ⊆
        ((rest p x ∪ {x}) ∪ univ.filter fun v => s(x, v) ∈ p.red) ∪ univ.filter fun v => s(x, v) ∈ p.blue := by
      intro v _
      simp only [mem_union, mem_rest, mem_singleton, mem_filter, mem_univ, true_and]
      tauto
    have h3 := card_le_card h2
    rw [card_univ, Fintype.card_fin] at h3
    refine h3.trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans ?_) _)) _))
    rw [card_singleton]
  have h1' : (n : ℝ) ≤ (rest p x).card + 1 + deg p.red x + deg p.blue x := by exact_mod_cast h1
  rw [pot, potential, card_nbr]
  set u : ℝ := (q : ℝ) + 1 - deg p.red x with hu
  have h4 := wt_nonneg hm0 u
  have h5 := wt_le hm0 u
  have h6 : wt m u * (cross p.blue (rest p x) (nbr p x) : ℝ) ≤ 8 / m * T :=
    mul_le_mul h5 hT (Nat.cast_nonneg _) (by positivity)
  have h7 : wt m u ^ 2 / 2 * (cross p.blue (rest p x) (rest p x) : ℝ) ≤ 32 / m ^ 2 * F := by
    refine mul_le_mul ?_ hF (Nat.cast_nonneg _) (by positivity)
    calc wt m u ^ 2 / 2 ≤ (8 / m) ^ 2 / 2 := by gcongr
      _ = 32 / m ^ 2 := by ring
  linarith

end TriangleGame.Lead
