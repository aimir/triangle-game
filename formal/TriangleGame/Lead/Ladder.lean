module

public import TriangleGame.Lead.Main

/-!
# The ladder

A long first phase: in every step a constant share of the vertices of a set `Y` gets almost one more lead.
See `LOG_BLUEPRINT.md`.
-/

@[expose] public section

open Finset Erdos778

namespace TriangleGame.Lead

variable {n q : ℕ}

/-! ### The star with an exceptional set -/

/-- Fewer blue pairs are better for Maker. -/
theorem Force.of_blue {p p' : Pos n} (h : Force q (fun _ => False) p') (hr : p.red = p'.red) (hb : p.blue ⊆ p'.blue) :
    Force q (fun _ => False) p := by
  induction h generalizing p with
  | done h => exact h.elim
  | threat h1 h2 h3 =>
    refine .threat (hr ▸ h1) (hr ▸ h2) (mem_opn.2 ?_)
    obtain ⟨h4, h5, h6⟩ := mem_opn.1 h3
    exact ⟨h4, hr ▸ h5, fun h => h6 (hb h)⟩
  | @move p' e he _ ih =>
    refine .move e ?_ fun S hS hc => ih (S \ p'.blue) ?_ ((card_le_card sdiff_subset).trans hc) ?_ ?_
    · simp only [Pos.opn, mem_sdiff, mem_union, not_or] at he ⊢
      exact ⟨he.1, hr ▸ he.2.1, fun h => he.2.2 (hb h)⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      have h3 := hS h1
      simp only [mem_sdiff, mem_union, not_or, hr] at h3 ⊢
      exact ⟨h3.1, h3.2.1, h2⟩
    · simp only [Pos.play, hr]
    · intro x hx
      simp only [Pos.play, mem_union, mem_sdiff] at hx ⊢
      have := @hb x
      tauto

/-- The pairs of `E` without an end in `W`. -/
def out (W : Finset (Fin n)) (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  E.filter fun e => ∀ w ∈ W, w ∉ e

theorem mem_out {W : Finset (Fin n)} {E : Finset (Sym2 (Fin n))} {a b : Fin n} :
    s(a, b) ∈ out W E ↔ s(a, b) ∈ E ∧ a ∉ W ∧ b ∉ W := by
  simp only [out, mem_filter, Sym2.mem_iff, not_or, and_congr_right_iff]
  refine fun _ => ⟨fun h => ⟨fun ha => (h a ha).1 rfl, fun hb => (h b hb).2 rfl⟩, fun h w hw => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact h.1 hw
  · rintro rfl
    exact h.2 hw

/-- The star lemma, where the blue pairs with an end in `P` do not count. Breaker gets all pairs between `x` and `P`
for free. -/
theorem star_win_off {m : ℝ} (hm : 24 ≤ m) (p : Pos n) (x : Fin n) (hl : s(x, x) ∉ p.red) (P : Finset (Fin n)) {T : ℝ}
    (hT : (cross p.blue (rest p x) (nbr p x) : ℝ) ≤ T)
    (h : m ^ 2 + m + 1 + 8 / m * T + 32 / m ^ 2 * (2 * (out P p.blue).card) +
      (q + 1 - deg p.red x : ℝ) * (q + 1 - deg p.red x + 1) / 2 + 1 + deg p.red x + (deg p.blue x + P.card) ≤ n) :
    Force q (fun _ => False) p := by
  set p' : Pos n := ⟨p.red, p.blue ∪ P.image fun y => s(x, y)⟩ with hp'
  have hrest : ∀ y ∈ rest p' x, y ∈ rest p x ∧ y ∉ P := by
    intro y hy
    simp only [mem_rest, hp', mem_union, not_or, mem_image, not_exists, not_and] at hy
    exact ⟨mem_rest.2 ⟨hy.1, hy.2.1, hy.2.2.1⟩, fun h => hy.2.2.2 y h rfl⟩
  -- A new blue pair contains `x`.
  have hold : ∀ a ∈ rest p' x, ∀ b, x ≠ b → s(a, b) ∈ p'.blue → s(a, b) ∈ p.blue := by
    intro a ha b hb hab
    simp only [hp', mem_union, mem_image, Sym2.eq_iff] at hab
    obtain h1 | ⟨y, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := hab
    · exact h1
    · exact absurd h1 (mem_rest.1 ha).1
    · exact absurd h1 hb
  have hdeg : deg p'.blue x ≤ deg p.blue x + P.card := by
    refine (card_le_card (t := (univ.filter fun w => s(x, w) ∈ p.blue) ∪ P) fun w hw => ?_).trans (card_union_le _ _)
    simp only [hp', mem_filter, mem_univ, true_and, mem_union, mem_image, Sym2.congr_right, exists_eq_right] at hw ⊢
    exact hw
  refine Force.of_blue (p' := p') (star_win hm p' x hl (T := T) (F := 2 * (out P p.blue).card) ?_ ?_ ?_) rfl
    subset_union_left
  · refine le_trans ?_ hT
    refine Nat.cast_le.2 (card_le_card fun z hz => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    refine mem_filter.2 ⟨mem_product.2 ⟨(hrest _ h3).1, h4⟩, hold _ h3 _ ?_ h2⟩
    rintro h5
    rw [← h5] at h4
    exact hl (mem_nbr.1 h4)
  · exact_mod_cast cross_le_two_mul fun a ha b hb hab =>
      mem_out.2 ⟨hold a ha b (mem_rest.1 hb).1 hab, (hrest a ha).2, (hrest b hb).2⟩
  · have h1 : (deg p'.blue x : ℝ) ≤ deg p.blue x + P.card := by exact_mod_cast hdeg
    change m ^ 2 + m + 1 + 8 / m * T + 32 / m ^ 2 * (2 * (out P p.blue).card) +
      (q + 1 - deg p.red x : ℝ) * (q + 1 - deg p.red x + 1) / 2 + 1 + deg p.red x + deg p'.blue x ≤ n
    linarith

/-! ### Pairs without an end in `W` -/

section Out

variable {E E' : Finset (Sym2 (Fin n))} {W P : Finset (Fin n)}

theorem out_union : out W (E ∪ E') = out W E ∪ out W E' := filter_union _ _ _

theorem out_anti (h : W ⊆ P) : out P E ⊆ out W E := fun e he => by
  simp only [out, mem_filter] at he ⊢
  exact ⟨he.1, fun w hw => he.2 w (h hw)⟩

/-- A pair with an end in `W` is counted in the sum of the degrees, and there are few pairs with two ends in `W`. -/
theorem sum_deg_add_out_le (W : Finset (Fin n)) : ∑ w ∈ W, deg E w + (out W E).card ≤ E.card + W.card ^ 2 := by
  have h1 : ∑ w ∈ W, deg E w = ∑ w ∈ W, deg (E.filter fun e => ¬ ∀ w ∈ W, w ∉ e) w := by
    refine sum_congr rfl fun w hw => congrArg card (filter_congr fun v _ => ?_)
    rw [mem_filter]
    exact ⟨fun h => ⟨h, fun h' => h' w hw (Sym2.mem_mk_left _ _)⟩, fun h => h.1⟩
  have h2 := sum_deg_le_card_add (E := E.filter fun e => ¬ ∀ w ∈ W, w ∉ e) W
  have h3 := card_filter_add_card_filter_not (s := E) fun e => ∀ w ∈ W, w ∉ e
  rw [out, h1]
  omega

theorem deg_le_card_add_out {v : Fin n} (hv : v ∉ W) : deg E v ≤ W.card + deg (out W E) v := by
  refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union, mem_out] at hw ⊢
  tauto

end Out

/-! ### The star after the ladder -/

/-- The inequalities between the numbers: `K` steps, sets `W` with `m` vertices, degrees at most `D`, and at most `q r`
turns. -/
structure Params (n q K m D r : ℕ) : Prop where
  m_le : 4096 * m ≤ q
  le_m : q ≤ 5000 * m
  K_le : 4 * K + 8 ≤ m
  pow : 2 * (K + 2) ^ 2 ≤ 2 ^ K
  deg : 2 * (K * m + q * r) ≤ m * D
  K_lt : K < D
  sq : D ^ 2 ≤ q
  quiet : (160000 * D ^ 2 * r) ^ 2 ≤ q
  board : (q : ℝ) ^ 2 / 2 + 5 * q ≤ n + 37 / 50 * K * q

variable {K m D r : ℕ}

/-- If the vertices of `O` have lead about `K` and most blue pairs have an end in the small set `P`, Maker wins with a
star. -/
theorem win_of_lead (h : Params n q K m D r) {p : Pos n} (hl : ∀ x, s(x, x) ∉ p.red) (hD : ∀ v, deg p.red v ≤ D)
    (hb : p.blue.card ≤ q * (q * r)) {P O : Finset (Fin n)} (hP : P.card ≤ K * m)
    (ho : (out P p.blue).card ≤ (K + 2) ^ 2 * m * q) (hO : m ≤ O.card * D)
    (hlead : ∀ x ∈ O, K * q + deg p.blue x ≤ q * deg p.red x + 2 * K * m) : Force q (fun _ => False) p := by
  have hm : 8 ≤ m := by have := h.K_le; omega
  have hOpos : 0 < O.card := by
    by_contra! h1
    rw [Nat.le_zero.1 h1] at hO
    omega
  obtain ⟨x, hx, hT⟩ := exists_quiet (card_pos.1 hOpos) hD
  -- Everything as real numbers.
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hOpos' : (0 : ℝ) < O.card := by exact_mod_cast hOpos
  have h1 : 4096 * (m : ℝ) ≤ q := by exact_mod_cast h.m_le
  have h2 : (q : ℝ) ≤ 5000 * m := by exact_mod_cast h.le_m
  have h3 : 4 * (K : ℝ) + 8 ≤ m := by exact_mod_cast h.K_le
  have h4 : (D : ℝ) ^ 2 ≤ q := by exact_mod_cast h.sq
  have h5 : (160000 * D ^ 2 * r : ℝ) ^ 2 ≤ q := by exact_mod_cast h.quiet
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) < q := by linarith
  -- The parameter of the star.
  set M := √((K + 2) * q / 8 : ℝ) with hM
  have hM2 : M ^ 2 = (K + 2) * q / 8 := Real.sq_sqrt (by positivity)
  have hM24 : 24 ≤ M := Real.le_sqrt_of_sq_le (by nlinarith)
  have hMq : M ≤ q / 4 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hMr : 80000 * D ^ 2 * r ≤ M := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hM0 : 0 < M := by linarith
  refine star_win_off hM24 p x (hl x) P (T := 10000 * D ^ 2 * r * q) (hT.trans ?_) ?_
  · rw [div_le_iff₀ hOpos']
    have h6 : (p.blue.card : ℝ) ≤ q * (q * r) := by exact_mod_cast hb
    have h7 : (m : ℝ) ≤ O.card * D := by exact_mod_cast hO
    calc 2 * (D : ℝ) * p.blue.card ≤ 2 * D * (q * (q * r)) := by gcongr
      _ ≤ 2 * D * (q * (5000 * m * r)) := by gcongr
      _ ≤ 2 * D * (q * (5000 * (O.card * D) * r)) := by gcongr
      _ = 10000 * D ^ 2 * r * q * O.card := by ring
  · -- The waste.
    have h6 : 8 / M * (10000 * D ^ 2 * r * q) ≤ q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM0]
      nlinarith
    have h7 : 32 / M ^ 2 * (2 * (out P p.blue).card) ≤ (K + 2) * q / 8 := by
      have h8 : ((out P p.blue).card : ℝ) ≤ (K + 2) ^ 2 * m * q := by exact_mod_cast ho
      have h9 : (K + 2 : ℝ) ^ 2 * m * q ≤ (K + 2) ^ 2 * (q / 4096) * q := by gcongr; linarith
      rw [hM2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have h8 : (P.card : ℝ) ≤ K * m := by exact_mod_cast hP
    have h9 : (K : ℝ) * q + deg p.blue x ≤ q * deg p.red x + 2 * K * m := by exact_mod_cast hlead x hx
    have h10 : (K : ℝ) * (4096 * m) ≤ K * q := mul_le_mul_of_nonneg_left h1 hK0
    have h11 : (deg p.red x : ℝ) ^ 2 ≤ q := by
      refine le_trans ?_ h4
      gcongr
      exact_mod_cast hD x
    have h12 : (0 : ℝ) ≤ deg p.red x := Nat.cast_nonneg _
    have h13 : 0 ≤ (K : ℝ) * q := by positivity
    have := h.board
    rw [hM2] at h7 ⊢
    linarith

/-! ### One step -/

/-- If the vertices of `Z` have few red pairs and there are few blue pairs between `Z` and `W`, one of the pairs is open. -/
theorem exists_open {p : Pos n} {Z W : Finset (Fin n)} (hZW : Disjoint Z W) {S : Finset (Sym2 (Fin n))}
    (hr : ∀ v ∈ Z, deg p.red v ≤ K) (hb : ∀ v ∈ Z, ∀ w ∈ W, s(v, w) ∈ p.blue → s(v, w) ∈ S)
    (h : 2 * S.card < Z.card * (W.card - K)) : ∃ v ∈ Z, ∃ w ∈ W, s(v, w) ∈ p.opn := by
  by_contra! hcon
  have h1 : ∀ v ∈ Z, W.card - K ≤ (W.filter fun w => s(v, w) ∈ p.blue).card := by
    intro v hv
    have h2 : W ⊆ (univ.filter fun w => s(v, w) ∈ p.red) ∪ W.filter fun w => s(v, w) ∈ p.blue := by
      intro w hw
      have h3 := hcon v hv w hw
      have h4 : v ≠ w := fun h => disjoint_left.1 hZW hv (h ▸ hw)
      rw [mem_opn] at h3
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have h3 : W.card ≤ deg p.red v + _ := (card_le_card h2).trans (card_union_le _ _)
    have := hr v hv
    omega
  have h2 := card_nsmul_le_sum _ _ _ h1
  rw [smul_eq_mul, ← cross_eq_sum] at h2
  exact absurd (h2.trans (cross_le_two_mul hb)) (not_le.2 h)

/-- If the average lead in `W` is at least `K + 1`, then many vertices of `W` have lead at least `K`. -/
theorem card_rich_ge {p : Pos n} {W : Finset (Fin n)} (hW : W.card = m) (hq : 0 < q) (hD : ∀ v, deg p.red v ≤ D)
    (h : (K + 1) * m * q + ∑ w ∈ W, deg p.blue w ≤ q * ∑ w ∈ W, deg p.red w) :
    m ≤ (W.filter fun w => K * q + deg p.blue w ≤ q * deg p.red w).card * D := by
  set O := W.filter fun w => K * q + deg p.blue w ≤ q * deg p.red w with hO
  have h1 : ∑ w ∈ W, q * deg p.red w ≤
      ∑ w ∈ W, ((if K * q + deg p.blue w ≤ q * deg p.red w then q * D else 0) + (K * q + deg p.blue w)) := by
    refine sum_le_sum fun w _ => ?_
    split_ifs with h2
    · exact (Nat.mul_le_mul_left q (hD w)).trans (Nat.le_add_right _ _)
    · omega
  rw [sum_add_distrib, ← sum_filter, ← hO, sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, hW,
    ← mul_sum] at h1
  refine Nat.le_of_mul_le_mul_right (c := q) ?_ hq
  have h2 : (K + 1) * m * q = m * (K * q) + m * q := by ring
  have h3 : O.card * D * q = O.card * (q * D) := by ring
  omega

/-- The invariant of one step. The step began in `p₀`, and Maker has played `j` pairs between `Z` and `W`, always with a
new vertex of `Z`. -/
structure Run (q D : ℕ) (p₀ : Pos n) (Z W : Finset (Fin n)) (j : ℕ) (p : Pos n) : Prop where
  reach : Reach q p₀ p
  card : p.red.card = p₀.red.card + j
  loop : ∀ x, s(x, x) ∉ p.red
  cap : ∀ v, deg p.red v ≤ D
  sum : ∑ w ∈ W, deg p.red w = ∑ w ∈ W, deg p₀.red w + j
  ex : ∃ V ⊆ Z, V.card = j ∧ (∀ v ∈ V, deg p.red v = deg p₀.red v + 1) ∧ ∀ v ∈ Z \ V, deg p.red v = deg p₀.red v

/-- The average lead in `W` is less than `K + 1`, where `m = |W|`. -/
def Low (q K m : ℕ) (W : Finset (Fin n)) (p : Pos n) : Prop :=
  q * ∑ w ∈ W, deg p.red w < (K + 1) * m * q + ∑ w ∈ W, deg p.blue w

/-- As long as the average lead in `W` is small, Breaker has few new pairs outside `W`. -/
theorem Run.out_le {p₀ p : Pos n} {Z W : Finset (Fin n)} {j : ℕ} (h : Run q D p₀ Z W j p) (h1 : Low q K m W p)
    (hW : W.card = m) (h₀ : ∑ w ∈ W, deg p₀.blue w ≤ q * ∑ w ∈ W, deg p₀.red w) :
    (out W (p.blue \ p₀.blue)).card ≤ (K + 1) * m * q + m ^ 2 := by
  have h2 : ∑ w ∈ W, deg p.blue w = ∑ w ∈ W, deg p₀.blue w + ∑ w ∈ W, deg (p.blue \ p₀.blue) w := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun w _ => deg_eq_add h.reach.blue
  have h3 := sum_deg_add_out_le (E := p.blue \ p₀.blue) W
  have h4 := h.reach.card_sdiff_le h.card.le
  rw [Low, h.sum, mul_add, h2] at h1
  rw [hW] at h3
  omega

/-- The position before step `i`: many vertices with lead about `i`, and few blue pairs outside the small set `P`. There
is room for `N` more turns. -/
structure Ladder (q K m D r i N : ℕ) (p : Pos n) : Prop where
  loop : ∀ x, s(x, x) ∉ p.red
  cap : ∀ v, deg p.red v ≤ D
  blue : p.blue.card ≤ q * p.red.card
  red : p.red.card + N ≤ q * r
  ex : ∃ P Y : Finset (Fin n), Disjoint Y P ∧ P.card ≤ i * m ∧ N ≤ Y.card ∧ (out P p.blue).card ≤ i * (K + 2) * m * q ∧
    ∀ v ∈ Y, deg p.red v = i ∧ deg p.blue v ≤ 2 * i * m

/-- The degrees after one turn between `Z` and `W`. -/
theorem Run.play {p₀ p : Pos n} {Z W V : Finset (Fin n)} {j : ℕ} (hZW : Disjoint Z W) (h : Run q D p₀ Z W j p)
    (hV : V ⊆ Z) (hVc : V.card = j) (hV1 : ∀ v ∈ V, deg p.red v = deg p₀.red v + 1)
    (hV2 : ∀ v ∈ Z \ V, deg p.red v = deg p₀.red v) {v w : Fin n} (hv : v ∈ Z \ V) (hw : w ∈ W) (ho : s(v, w) ∈ p.opn)
    (hvD : deg p.red v < D) (hwD : deg p.red w < D) {S : Finset (Sym2 (Fin n))} (hS : S.card ≤ q) :
    Run q D p₀ Z W (j + 1) (p.play s(v, w) S) := by
  obtain ⟨hvw, hor, -⟩ := mem_opn.1 ho
  obtain ⟨hvZ, hvV⟩ := mem_sdiff.1 hv
  have hother : ∀ u, u ≠ v → u ≠ w → deg (p.play s(v, w) S).red u = deg p.red u := fun u h1 h2 =>
    deg_insert_of_notMem h1 h2
  have hleft : deg (p.play s(v, w) S).red v = deg p.red v + 1 := deg_insert_left hor
  have hright : deg (p.play s(v, w) S).red w = deg p.red w + 1 := deg_insert_right hor
  have hZw : ∀ u ∈ Z, u ≠ w := fun u hu h1 => disjoint_left.1 hZW hu (h1 ▸ hw)
  refine ⟨h.reach.trans (.play ho hS), by rw [card_red_play ho, h.card, add_assoc], fun x hx => ?_, fun u => ?_, ?_,
    insert v V, insert_subset hvZ hV, by rw [card_insert_of_notMem hvV, hVc], fun u hu => ?_, fun u hu => ?_⟩
  · rw [Pos.play, mem_insert, Sym2.eq_iff] at hx
    refine hx.elim (fun h1 => hvw ?_) (h.loop x)
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h1
    exacts [h1.symm.trans h2, h2.symm.trans h1]
  · by_cases h1 : u = v
    · rw [h1, hleft]
      exact hvD
    by_cases h2 : u = w
    · rw [h2, hright]
      exact hwD
    · rw [hother u h1 h2]
      exact h.cap u
  · rw [← add_assoc, ← h.sum, ← add_sum_erase _ _ hw, ← add_sum_erase W (deg p.red) hw, hright, add_right_comm]
    congr 2
    refine sum_congr rfl fun u hu => hother u ?_ (mem_erase.1 hu).1
    rintro rfl
    exact disjoint_left.1 hZW hvZ (mem_erase.1 hu).2
  · obtain rfl | hu := mem_insert.1 hu
    · rw [hleft, hV2 u hv]
    · rw [hother u (fun h1 => hvV (h1 ▸ hu)) (hZw u (hV hu)), hV1 u hu]
  · simp only [mem_sdiff, mem_insert, not_or] at hu
    rw [hother u hu.2.1 (hZw u hu.1), hV2 u (mem_sdiff.2 ⟨hu.1, hu.2.2⟩)]

/-- Outside `P ∪ W` there are only blue pairs from before the step, and new ones outside `W`. -/
theorem out_union_le {p₀ p : Pos n} {P W : Finset (Fin n)} :
    (out (P ∪ W) p.blue).card ≤ (out P p₀.blue).card + (out W (p.blue \ p₀.blue)).card := by
  refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
  by_cases h : e ∈ p₀.blue
  · refine mem_union_left _ (out_anti (P := P ∪ W) subset_union_left ?_)
    exact mem_filter.2 ⟨h, (mem_filter.1 he).2⟩
  · refine mem_union_right _ (out_anti (P := P ∪ W) subset_union_right ?_)
    exact mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_filter.1 he).1, h⟩, (mem_filter.1 he).2⟩

/-- Step `i` begins in the position `p₀`: `W` is a part of the set `Y` of `Ladder`, and `Z` is the rest of `Y`. -/
structure Start (q K m r i N : ℕ) (p₀ : Pos n) (P Z W : Finset (Fin n)) : Prop where
  lt : i < K
  large : q * 2 ^ K ≤ N
  blue : p₀.blue.card ≤ q * p₀.red.card
  red : p₀.red.card + 2 ^ 18 * N ≤ q * r
  ZW : Disjoint Z W
  ZP : Disjoint Z P
  WP : Disjoint W P
  cardP : P.card ≤ i * m
  cardW : W.card = m
  cardZ : 2 ^ 18 * N ≤ Z.card + m
  few : (out P p₀.blue).card ≤ i * (K + 2) * m * q
  degZ : ∀ v ∈ Z, deg p₀.red v = i ∧ deg p₀.blue v ≤ 2 * i * m
  degW : ∀ w ∈ W, deg p₀.red w = i ∧ deg p₀.blue w ≤ 2 * i * m

section Step

variable {i N j : ℕ} {p₀ p : Pos n} {P Z W : Finset (Fin n)}

theorem Start.sum_red (hs : Start q K m r i N p₀ P Z W) : ∑ w ∈ W, deg p₀.red w = m * i := by
  rw [sum_congr rfl fun w hw => (hs.degW w hw).1, sum_const, smul_eq_mul, hs.cardW]

/-- Before the step the leads in `W` are not negative. -/
theorem Start.sum_blue (h : Params n q K m D r) (hs : Start q K m r i N p₀ P Z W) :
    ∑ w ∈ W, deg p₀.blue w ≤ q * ∑ w ∈ W, deg p₀.red w := by
  rw [hs.sum_red]
  calc ∑ w ∈ W, deg p₀.blue w ≤ ∑ w ∈ W, 2 * i * m := sum_le_sum fun w hw => (hs.degW w hw).2
    _ = 2 * m * (m * i) := by rw [sum_const, smul_eq_mul, hs.cardW]; ring
    _ ≤ q * (m * i) := Nat.mul_le_mul_right _ (by have := h.m_le; omega)

/-- Some inequalities between products. -/
theorem Start.mul_le (h : Params n q K m D r) (hs : Start q K m r i N p₀ P Z W) :
    8 ≤ m ∧ q ≤ N ∧ m ^ 2 + q ≤ m * q ∧ 2 * (K + 2) ^ 2 * (m * q) ≤ m * N := by
  have hm8 : 8 ≤ m := by have := h.K_le; omega
  refine ⟨hm8, (Nat.le_mul_of_pos_right _ (by positivity)).trans hs.large, by have := h.m_le; nlinarith, ?_⟩
  calc 2 * (K + 2) ^ 2 * (m * q) ≤ 2 ^ K * (m * q) := Nat.mul_le_mul_right _ h.pow
    _ = m * (q * 2 ^ K) := by ring
    _ ≤ m * N := Nat.mul_le_mul_left _ hs.large

theorem Start.run (h : Params n q K m D r) (hs : Start q K m r i N p₀ P Z W) (hl : ∀ x, s(x, x) ∉ p₀.red)
    (hD : ∀ v, deg p₀.red v ≤ D) : Run q D p₀ Z W 0 p₀ ∧ Low q K m W p₀ := by
  obtain ⟨hm, hN, -, -⟩ := hs.mul_le h
  refine ⟨⟨.refl _, rfl, hl, hD, rfl, ∅, empty_subset _, rfl, by simp, by simp⟩, ?_⟩
  rw [Low, hs.sum_red]
  have h1 : q * (m * i) ≤ q * (m * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs.lt.le)
  have h2 : (K + 1) * m * q = q * (m * K) + m * q := by ring
  have h3 : 0 < m * q := Nat.mul_pos (by omega) (by have := h.m_le; omega)
  omega

/-- Maker finds an open pair that he may use. -/
theorem Start.exists_open (h : Params n q K m D r) (hs : Start q K m r i N p₀ P Z W) (hr : Run q D p₀ Z W j p)
    (hj : j < 2 * N) {V : Finset (Fin n)} (hV : V ⊆ Z) (hVc : V.card = j) (hZr : ∀ v ∈ Z \ V, deg p.red v = i) :
    ∃ v ∈ Z \ V, ∃ w ∈ W, deg p.red w < D ∧ s(v, w) ∈ p.opn := by
  obtain ⟨hm, hqN, hmm, hKm⟩ := hs.mul_le h
  have hm' := h.m_le
  -- At least half of `W` may be used.
  set W' := W.filter fun w => ¬ D ≤ deg p.red w with hW'
  have hW'c : m ≤ 2 * W'.card := by
    have h1 : (W.filter fun w => D ≤ deg p.red w).card * D ≤ ∑ w ∈ W, deg p.red w := by
      rw [← smul_eq_mul]
      exact (card_nsmul_le_sum _ _ _ fun w hw => (mem_filter.1 hw).2).trans
        (sum_le_sum_of_subset (filter_subset _ _))
    have h2 : _ + W'.card = _ := card_filter_add_card_filter_not (s := W) fun w => D ≤ deg p.red w
    rw [hr.sum, hs.sum_red] at h1
    rw [hs.cardW] at h2
    have h3 : m * i ≤ K * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hs.lt.le
    have h4 := h.deg
    have h5 : 2 * (W.filter fun w => D ≤ deg p.red w).card ≤ m := by
      refine Nat.le_of_mul_le_mul_right (c := D) ?_ (by have := h.K_lt; omega)
      rw [mul_assoc]
      have := hs.red
      omega
    omega
  obtain ⟨v, hv, w, hw, ho⟩ : ∃ v ∈ Z \ V, ∃ w ∈ W', s(v, w) ∈ p.opn := by
    refine Lead.exists_open (K := K) (S := out P p₀.blue ∪ (p.blue \ p₀.blue))
      (disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right (filter_subset _ _) hs.ZW))
      (fun v hv => (hZr v hv).le.trans hs.lt.le) (fun v hv w hw hb => ?_) ?_
    · rw [mem_union, mem_sdiff, mem_out]
      have h1 := disjoint_left.1 hs.ZP (mem_sdiff.1 hv).1
      have h2 := disjoint_left.1 hs.WP (mem_filter.1 hw).1
      tauto
    · have h1 := card_union_le (out P p₀.blue) (p.blue \ p₀.blue)
      have h2 := hr.reach.card_sdiff_le hr.card.le
      have h3 : 2 ^ 17 * N ≤ (Z \ V).card := by have := hs.cardZ; rw [card_sdiff_of_subset hV, hVc]; omega
      have h4 : m ≤ 4 * (W'.card - K) := by have := h.K_le; omega
      have h5 : 2 ^ 17 * N * m ≤ (Z \ V).card * (4 * (W'.card - K)) := Nat.mul_le_mul h3 h4
      have h6 : i * (K + 2) * m * q ≤ (K + 2) ^ 2 * (m * q) := by
        calc i * (K + 2) * m * q = i * (K + 2) * (m * q) := by ring
          _ ≤ (K + 2) ^ 2 * (m * q) := Nat.mul_le_mul_right _ (by have := hs.lt; nlinarith)
      have h7 : q * j ≤ 5000 * m * (2 * N) := Nat.mul_le_mul h.le_m hj.le
      have h8 : 0 < m * N := Nat.mul_pos (by omega) (by omega)
      have h9 := hs.few
      nlinarith
  obtain ⟨hwW, hwD⟩ := mem_filter.1 hw
  exact ⟨v, hv, w, hwW, not_le.1 hwD, ho⟩

/-- When the average lead in `W` is large, Maker wins with a star. -/
theorem Start.win (h : Params n q K m D r) (hs : Start q K m r i N p₀ P Z W) (hr : Run q D p₀ Z W j p) (hj : j ≤ 2 * N)
    (hlow : ¬ Low q K m W p) (ho : (out W (p.blue \ p₀.blue)).card ≤ (K + 1) * m * q + m ^ 2 + q) :
    Force q (fun _ => False) p := by
  obtain ⟨hm, hqN, hmm, -⟩ := hs.mul_le h
  have hq := h.m_le
  have hi := hs.lt
  refine win_of_lead h hr.loop hr.cap ?_ (P := P ∪ W) ?_ ?_
    (card_rich_ge hs.cardW (by omega) hr.cap (not_lt.1 hlow)) fun x hx => (mem_filter.1 hx).2.trans (Nat.le_add_right _ _)
  · have h1 : q * p.red.card ≤ q * (q * r) := Nat.mul_le_mul_left _ (by have := hr.card; have := hs.red; omega)
    have := hr.reach.card
    have := hs.blue
    omega
  · have h1 : (i + 1) * m ≤ K * m := Nat.mul_le_mul_right _ hi
    refine (card_union_le _ _).trans (le_trans ?_ h1)
    rw [hs.cardW, add_one_mul]
    exact Nat.add_le_add_right hs.cardP _
  · refine (out_union_le (p₀ := p₀)).trans ((Nat.add_le_add hs.few ho).trans ?_)
    have h1 : (i + 1) * ((K + 2) * (m * q)) ≤ (K + 2) * ((K + 2) * (m * q)) := Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-- After the last turn: the new set `Y` are the vertices that were played and have few new blue pairs outside `W`. -/
theorem Start.finish (h : Params n q K m D r) (hs : Start q K m r i N p₀ P Z W) (hr : Run q D p₀ Z W (2 * N) p)
    (hlow : Low q K m W p) : Ladder q K m D r (i + 1) N p := by
  obtain ⟨hm, hqN, hmm, hKm⟩ := hs.mul_le h
  obtain ⟨V, hV, hVc, hV1, -⟩ := hr.ex
  have hout := hr.out_le hlow hs.cardW (hs.sum_blue h)
  set E := p.blue \ p₀.blue with hE
  set Y' := V.filter fun v => ¬ m < deg (out W E) v with hY'
  have hY'c : N ≤ Y'.card := by
    have h1 : (V.filter fun v => m < deg (out W E) v).card * m ≤ ∑ v ∈ V, deg (out W E) v := by
      rw [← smul_eq_mul]
      exact (card_nsmul_le_sum _ _ _ fun w hw => (mem_filter.1 hw).2.le).trans
        (sum_le_sum_of_subset (filter_subset _ _))
    have h2 := sum_deg_le (E := out W E) V
    have h3 : _ + Y'.card = _ := card_filter_add_card_filter_not (s := V) fun v => m < deg (out W E) v
    have h4 : (V.filter fun v => m < deg (out W E) v).card ≤ N := by
      refine Nat.le_of_mul_le_mul_right (c := m) ?_ (by omega)
      nlinarith
    omega
  refine ⟨hr.loop, hr.cap, ?_, ?_, P ∪ W, Y', ?_, ?_, hY'c, ?_, fun v hv => ?_⟩
  · have := hr.reach.card
    have := hs.blue
    omega
  · have := hs.red
    rw [hr.card]
    omega
  · have h1 : Y' ⊆ Z := (filter_subset _ _).trans hV
    exact disjoint_union_right.2 ⟨disjoint_of_subset_left h1 hs.ZP, disjoint_of_subset_left h1 hs.ZW⟩
  · refine (card_union_le _ _).trans ?_
    rw [hs.cardW, add_one_mul]
    exact Nat.add_le_add_right hs.cardP _
  · refine (out_union_le (p₀ := p₀)).trans ((Nat.add_le_add hs.few hout).trans ?_)
    nlinarith
  · obtain ⟨hvV, hvE⟩ := mem_filter.1 hv
    have hvZ := hV hvV
    obtain ⟨h1, h2⟩ := hs.degZ v hvZ
    refine ⟨by rw [hV1 v hvV, h1], ?_⟩
    have h3 := deg_le_card_add_out (E := E) (disjoint_left.1 hs.ZW hvZ)
    rw [hs.cardW] at h3
    rw [deg_eq_add hr.reach.blue, ← hE]
    have h4 : 2 * (i + 1) * m = 2 * i * m + 2 * m := by ring
    omega

/-- One step of the ladder, or Maker wins on the way. -/
theorem ladder_step (h : Params n q K m D r) (hi : i < K) (hN : q * 2 ^ K ≤ N)
    (hp : Ladder q K m D r i (2 ^ 18 * N) p₀) : Force q (Ladder q K m D r (i + 1) N) p₀ := by
  obtain ⟨P, Y, hYP, hPc, hYc, hPo, hY⟩ := hp.ex
  have hm : m ≤ Y.card := by
    have := h.m_le
    have : q ≤ N := (Nat.le_mul_of_pos_right _ (by positivity)).trans hN
    omega
  obtain ⟨W, hWY, hWc⟩ := exists_subset_card_eq hm
  have hs : Start q K m r i N p₀ P (Y \ W) W := by
    refine ⟨hi, hN, hp.blue, hp.red, sdiff_disjoint, disjoint_of_subset_left sdiff_subset hYP,
      disjoint_of_subset_left hWY hYP, hPc, hWc, ?_, hPo, fun v hv => hY v (mem_sdiff.1 hv).1, fun w hw => hY w (hWY hw)⟩
    rwa [← hWc, card_sdiff_add_card_eq_card hWY]
  refine (Force.iterate (I := fun j p => Run q D p₀ (Y \ W) W j p ∧ Low q K m W p) (2 * N) (fun j hj p hr => ?_)
    (hs.run h hp.loop hp.cap)).mono fun p hr => hs.finish h hr.1 hr.2
  obtain ⟨hr, hlow⟩ := hr
  obtain ⟨V, hV, hVc, hV1, hV2⟩ := hr.ex
  have hZr : ∀ v ∈ (Y \ W) \ V, deg p.red v = i := fun v hv => by rw [hV2 v hv, (hs.degZ v (mem_sdiff.1 hv).1).1]
  obtain ⟨v, hv, w, hw, hwD, ho⟩ := hs.exists_open h hr hj hV hVc hZr
  refine .move s(v, w) ho fun S _ hS => ?_
  have hr' := hr.play hs.ZW hV hVc hV1 hV2 hv hw ho (by rw [hZr v hv]; exact hi.trans h.K_lt) hwD hS
  by_cases hlow' : Low q K m W (p.play s(v, w) S)
  · exact .done ⟨hr', hlow'⟩
  · -- The average lead in `W` is large now. In this turn there were at most `q` new blue pairs.
    refine (hs.win h hr' hj hlow' ?_).mono fun _ => False.elim
    have h1 := hr.out_le hlow hWc (hs.sum_blue h)
    have h2 : out W ((p.play s(v, w) S).blue \ p₀.blue) ⊆ out W (p.blue \ p₀.blue) ∪ S := by
      intro e he
      simp only [out, Pos.play, mem_filter, mem_sdiff, mem_union] at he ⊢
      tauto
    exact (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add h1 hS))

end Step

/-- Maker wins with the ladder: `K` steps and then a star. Before step `i` he needs `q 2 ^ (K + 18 (K - i))` vertices. -/
theorem force_of_params (h : Params n q K m D (2 ^ (19 * K))) (hn : q * 2 ^ (19 * K) ≤ n) :
    Force q (fun _ => False) (Pos.start n) := by
  have hstart : Ladder q K m D (2 ^ (19 * K)) 0 (q * 2 ^ (K + 18 * (K - 0))) (Pos.start n) := by
    have h1 : K + 18 * (K - 0) = 19 * K := by omega
    rw [h1]
    refine ⟨by simp [Pos.start], by simp [Pos.start, deg], by simp [Pos.start], by simp [Pos.start], ∅, univ,
      disjoint_empty_right _, by simp, by rwa [card_univ, Fintype.card_fin], by simp [Pos.start, out],
      by simp [Pos.start, deg]⟩
  refine (Force.iterate (I := fun i p => Ladder q K m D (2 ^ (19 * K)) i (q * 2 ^ (K + 18 * (K - i))) p) K
    (fun i hi p hp => ladder_step h hi (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))) ?_)
    hstart).bind fun p hp => ?_
  · have h1 : K + 18 * (K - i) = 18 + (K + 18 * (K - (i + 1))) := by omega
    rw [h1, pow_add] at hp
    convert hp using 1
    ring
  · -- After the last step all vertices of `Y` have lead about `K`.
    obtain ⟨P, Y, -, hPc, hYc, hPo, hY⟩ := hp.ex
    have hq := h.m_le
    refine win_of_lead h hp.loop hp.cap ?_ hPc (hPo.trans ?_) (O := Y) ?_ fun x hx => ?_
    · exact hp.blue.trans (Nat.mul_le_mul_left _ (by have := hp.red; omega))
    · calc K * (K + 2) * m * q = K * (K + 2) * (m * q) := by ring
        _ ≤ (K + 2) ^ 2 * (m * q) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (K + 2) ^ 2 * m * q := by ring
    · have h1 : q ≤ Y.card := (Nat.le_mul_of_pos_right _ (by positivity)).trans hYc
      calc m ≤ Y.card := by omega
        _ ≤ Y.card * D := Nat.le_mul_of_pos_right _ (by have := h.K_lt; omega)
    · obtain ⟨h1, h2⟩ := hY x hx
      rw [h1, mul_comm K q]
      omega

end TriangleGame.Lead
