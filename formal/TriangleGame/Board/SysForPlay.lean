module

public import TriangleGame.Board.Flags

/-!
# Clocks and kernels of a play, for the averages over the classes

Elementary facts about a play with `Basic K P T`: every pair is closed at most once, the clocks grow, few pairs at a
vertex are closed in one cell (strip bound), and the kernels `D` are sums over sets of turns.
-/

@[expose] public section

open Finset

namespace TriangleGame.SysForAux

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T : ℕ}

/-! ### Open and closed pairs -/

theorem mem_op {t : ℕ} {e : Pr n} :
    e ∈ op P t ↔ e ∈ Erdos778.boardEdges n ∧ ∀ s < t, e ∉ insert (P s).m (P s).cl := by
  simp only [op, opn, closedAt, mem_sdiff, mem_biUnion, mem_range, not_exists, not_and]

theorem mem_board {x y : Fin n} : s(x, y) ∈ Erdos778.boardEdges n ↔ x ≠ y := by simp

theorem op_anti {t t' : ℕ} (h : t ≤ t') : op P t' ⊆ op P t := fun e he => by
  rw [mem_op] at he ⊢
  exact ⟨he.1, fun s hs => he.2 s (hs.trans_le h)⟩

theorem mem_Ot {t : ℕ} {x y : Fin n} : y ∈ Ot P t x ↔ s(x, y) ∈ op P t := by simp [Ot, Nb]

theorem mem_Nt {t : ℕ} {x y : Fin n} : y ∈ Nt P t x ↔ s(x, y) ∈ redAt P t := by simp [Nt, Nb]

theorem Ot_anti {t t' : ℕ} (h : t ≤ t') (x : Fin n) : Ot P t' x ⊆ Ot P t x := fun y hy => by
  rw [mem_Ot] at hy ⊢; exact op_anti h hy

theorem Nt_mono {t t' : ℕ} (h : t ≤ t') (x : Fin n) : Nt P t x ⊆ Nt P t' x := fun y hy => by
  rw [mem_Nt] at hy ⊢
  simp only [redAt, mem_image, mem_range] at hy ⊢
  obtain ⟨s, hs, h2⟩ := hy
  exact ⟨s, hs.trans_le h, h2⟩

theorem not_mem_Ot_self (t : ℕ) (x : Fin n) : x ∉ Ot P t x := by
  rw [mem_Ot, mem_op, mem_board]; simp

theorem closed_mem_op (hB : Basic K P T) {s : ℕ} (hs : s < T) {e : Pr n} (he : e ∈ insert (P s).m (P s).cl) :
    e ∈ op P s := by
  rcases mem_insert.1 he with rfl | he
  · exact hB.legal.maker_mem s hs
  · exact mem_of_mem_erase (hB.legal.cl_sub s hs he)

theorem closed_once (hB : Basic K P T) {s s' : ℕ} (hs : s < T) (hs' : s' < T) {e : Pr n}
    (he : e ∈ insert (P s).m (P s).cl) (he' : e ∈ insert (P s').m (P s').cl) : s = s' := by
  rcases lt_trichotomy s s' with h | h | h
  · exact absurd he ((mem_op.1 (closed_mem_op hB hs' he')).2 s h)
  · exact h
  · exact absurd he' ((mem_op.1 (closed_mem_op hB hs he)).2 s' h)

theorem free_closed (hB : Basic K P T) {s : ℕ} (hs : s < T) {e : Pr n} (he : e ∈ (P s).free) :
    e ∈ insert (P s).m (P s).cl :=
  mem_insert_of_mem (hB.legal.free_sub s hs he)

theorem free_ne (hB : Basic K P T) {s : ℕ} (hs : s < T) {x y : Fin n} (he : s(x, y) ∈ (P s).free) : x ≠ y :=
  mem_board.1 (mem_op.1 (closed_mem_op hB hs (free_closed hB hs he))).1

theorem hit_thr {t : ℕ} {x y : Fin n} (h : y ∈ hitBy P t x) : s(x, y) ∈ thr P t := by
  simp only [hitBy, mem_filter, mem_univ, true_and, mem_inter, mem_Ot, mem_Nt] at h
  obtain ⟨k, h1, h2, h3⟩ := h
  exact mem_filter.2 ⟨h3, x, k, y, h1, rfl, h2⟩

theorem hit_closed (hB : Basic K P T) {s : ℕ} (hs : s < T) {x y : Fin n} (h : y ∈ hitBy P s x) :
    s(x, y) ∈ insert (P s).m (P s).cl := by
  refine mem_insert_of_mem ?_
  rw [(hB.turn s hs).cl_eq]
  exact mem_union_left _ ((hB.turn s hs).thr_sub (hit_thr h))

theorem hit_not_free (hB : Basic K P T) {s : ℕ} (hs : s < T) {x y : Fin n} (h : y ∈ hitBy P s x) :
    s(x, y) ∉ (P s).free := fun h' => (mem_sdiff.1 ((hB.turn s hs).free_sub h')).2 (hit_thr h)

/-- The set of the `y` with `xy ∈ E` is not larger than `E`. -/
theorem card_at_le (E : Finset (Pr n)) (x : Fin n) : (univ.filter fun y => s(x, y) ∈ E).card ≤ E.card := by
  refine card_le_card_of_injOn (fun y => s(x, y)) (fun y hy => by simpa using hy) ?_
  intro y _ y' _ h
  exact Sym2.congr_right.1 h

/-- The sum over all vertices counts every pair at most twice. -/
theorem sum_card_at_le (E : Finset (Pr n)) : ∑ x : Fin n, (univ.filter fun y => s(x, y) ∈ E).card ≤ 2 * E.card := by
  have h1 : ∑ x : Fin n, (univ.filter fun y => s(x, y) ∈ E).card
      = ((univ : Finset (Fin n × Fin n)).filter fun p => s(p.1, p.2) ∈ E).card := by
    rw [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => card_filter _ _
  rw [h1]
  refine card_le_mul_card_image_of_maps_to (f := fun p : Fin n × Fin n => s(p.1, p.2)) (fun p hp => (mem_filter.1 hp).2) 2 ?_
  intro e _
  induction e using Sym2.ind with
  | _ a b =>
    refine (card_le_card (t := {(a, b), (b, a)}) ?_).trans card_le_two
    rintro ⟨u, v⟩ h
    have := (mem_filter.1 h).2
    simp only [Sym2.eq_iff] at this
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    exact this

/-! ### Clocks -/

theorem clk_diff (K : Cst) (P : Course (Pr n)) {t t' : ℕ} (h : t ≤ t') (x : Fin n) :
    ((t' : ℝ) - t) / (n * K.q n) + (((Ot P t x).card : ℝ) - (Ot P t' x).card) / n ≤ clk K P t' x - clk K P t x := by
  have h1 : ((Nt P t x).card : ℝ) / K.q n ≤ (Nt P t' x).card / K.q n := by
    gcongr; exact Nt_mono h x
  unfold clk
  have : ((t' : ℝ) - t) / (n * K.q n) = t' / (n * K.q n) - t / (n * K.q n) := sub_div _ _ _
  have h2 : (((Ot P t x).card : ℝ) - (Ot P t' x).card) / n
    = ((n : ℝ) - 1 - (Ot P t' x).card) / n - ((n : ℝ) - 1 - (Ot P t x).card) / n := by ring
  rw [this, h2]; linarith

theorem clk_mono (K : Cst) (P : Course (Pr n)) {t t' : ℕ} (h : t ≤ t') (x : Fin n) : clk K P t x ≤ clk K P t' x := by
  have h1 := clk_diff K P h x
  have h2 : (0 : ℝ) ≤ ((t' : ℝ) - t) / (n * K.q n) :=
    div_nonneg (sub_nonneg.2 (by exact_mod_cast h)) (by positivity)
  have h3 : (0 : ℝ) ≤ (((Ot P t x).card : ℝ) - (Ot P t' x).card) / n :=
    div_nonneg (sub_nonneg.2 (by exact_mod_cast card_le_card (Ot_anti h x))) (by positivity)
  linarith

theorem cl_mono (K : Cst) (R : ℕ) (P : Course (Pr n)) {t t' : ℕ} (h : t ≤ t') (x : Fin n) :
    cl K R P t x ≤ cl K R P t' x := by
  unfold cl cellOf
  exact max_le_max le_rfl (Nat.ceil_mono (mul_le_mul_of_nonneg_left (clk_mono K P h x) (by positivity)))

theorem one_le_cl (K : Cst) (R : ℕ) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : 1 ≤ cl K R P t x := le_max_left _ _

theorem cl_le_iff {R : ℕ} {t i : ℕ} (hi : 1 ≤ i) (x : Fin n) :
    cl K R P t x ≤ i ↔ R * clk K P t x ≤ i := by
  unfold cl cellOf
  rw [max_le_iff, Nat.ceil_le]
  exact and_iff_right hi

theorem le_of_cl_eq (hB : Basic K P T) {R : ℕ} {t i : ℕ} (ht : t ≤ T) {x : Fin n} (h : i ≤ cl K R P t x) :
    (i : ℝ) - 1 ≤ R * clk K P t x := by
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (hB.clk_nonneg t ht x)
  rcases Nat.lt_or_ge i 2 with hi | hi
  · have : (i : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hi
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    by_contra hlt
    push Not at hlt
    have : cl K R P t x ≤ j := (cl_le_iff (by omega) x).2 (by push_cast at hlt; linarith)
    omega

theorem C₀_pos (K : Cst) : 0 < K.C₀ := by
  have h1 := K.η_pos
  have h2 : 0 < K.β := by linarith [K.β_gt]
  unfold Cst.C₀; positivity

theorem one_le_N (K : Cst) (Z : Str) : 1 ≤ Z.N K := by
  have h1 : (0 : ℝ) < Z.R := by exact_mod_cast Z.R_pos
  have hT : 0 < K.T₁ := by have := C₀_pos K; unfold Cst.T₁; linarith
  exact Nat.one_le_ceil_iff.2 (by positivity)

theorem cl_le_N (hB : Basic K P T) (Z : Str) {t : ℕ} (ht : t ≤ T) (x : Fin n) : cl K Z.R P t x ≤ Z.N K := by
  rw [cl_le_iff (one_le_N K Z)]
  unfold Str.N
  refine le_trans ?_ (Nat.le_ceil _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hB.clk_le t ht x) (by positivity)

theorem cl_mem (hB : Basic K P T) (Z : Str) {t : ℕ} (ht : t ≤ T) (x : Fin n) : cl K Z.R P t x ∈ Icc 1 (Z.N K) :=
  mem_Icc.2 ⟨one_le_cl _ _ _ _ _, cl_le_N hB Z ht x⟩

/-! ### The strip bound -/

open Classical in
/-- The `y` for which `xy` is closed while the clock of `x` is in the cell `i`. -/
noncomputable def strip (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (i : ℕ) : Finset (Fin n) :=
  univ.filter fun y => ∃ s < T, s(x, y) ∈ insert (P s).m (P s).cl ∧ cl K R P s x = i

theorem strip_card (hB : Basic K P T) {R : ℕ} (hR : 0 < R) (x : Fin n) (i : ℕ) :
    ((strip K R P T x i).card : ℝ) ≤ n / R + 3 * K.q n := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  set S := (range T).filter fun s => cl K R P s x = i with hS
  by_cases hne : S.Nonempty
  · set a := S.min' hne
    set b := S.max' hne
    have ha := mem_filter.1 (S.min'_mem hne)
    have hb := mem_filter.1 (S.max'_mem hne)
    have hab : a ≤ b := S.min'_le_max' hne
    have haT := mem_range.1 ha.1
    have hbT := mem_range.1 hb.1
    have hsub : strip K R P T x i ⊆ (Ot P a x \ Ot P b x) ∪ univ.filter fun y => s(x, y) ∈ insert (P b).m (P b).cl := by
      intro y hy
      obtain ⟨s, hs, h1, h2⟩ := (mem_filter.1 hy).2
      have hsS : s ∈ S := mem_filter.2 ⟨mem_range.2 hs, h2⟩
      rcases (S.le_max' s hsS).lt_or_eq with h | h
      · refine mem_union_left _ (mem_sdiff.2 ⟨mem_Ot.2 (op_anti (S.min'_le s hsS) (closed_mem_op hB hs h1)), ?_⟩)
        intro h'
        exact (mem_op.1 (mem_Ot.1 h')).2 s h h1
      · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        have : b = s := h.symm
        rw [this]; exact h1
    have h1 : ((Ot P a x \ Ot P b x).card : ℝ) ≤ n / R := by
      have hd := clk_diff K P hab x
      have h2 : (0 : ℝ) ≤ ((b : ℝ) - a) / (n * K.q n) :=
        div_nonneg (sub_nonneg.2 (by exact_mod_cast hab)) (by positivity)
      rw [card_sdiff_of_subset (Ot_anti hab x), Nat.cast_sub (card_le_card (Ot_anti hab x))]
      have h3 := le_of_cl_eq hB haT.le ha.2.ge
      have h4 := (cl_le_iff (K := K) (R := R) (P := P) (t := b) (i := i)
        (by rw [← hb.2]; exact one_le_cl _ _ _ _ _) x).1 hb.2.le
      have h5 : clk K P b x - clk K P a x ≤ 1 / R := by
        rw [le_div_iff₀ hR']; linarith
      have hn : (0 : ℝ) < n := by
        have : 0 < n := x.pos
        exact_mod_cast this
      have h6 : (((Ot P a x).card : ℝ) - (Ot P b x).card) / n ≤ 1 / R := by linarith
      rw [div_le_iff₀ hn] at h6
      calc _ ≤ _ := h6
        _ = _ := by ring
    have h2 : (((univ.filter fun y => s(x, y) ∈ insert (P b).m (P b).cl).card : ℕ) : ℝ) ≤ 3 * K.q n :=
      le_trans (by exact_mod_cast card_at_le _ x) (hB.closed_card b hbT)
    have h3 : ((strip K R P T x i).card : ℝ) ≤
        (Ot P a x \ Ot P b x).card + (univ.filter fun y => s(x, y) ∈ insert (P b).m (P b).cl).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith
  · have : strip K R P T x i = ∅ := by
      refine filter_eq_empty_iff.2 fun y _ => ?_
      rintro ⟨s, hs, -, h2⟩
      exact hne ⟨s, mem_filter.2 ⟨mem_range.2 hs, h2⟩⟩
    rw [this]; simp only [card_empty, Nat.cast_zero]; positivity

/-! ### Kernels as sums over sets of turns -/

/-- The weight of `xy`, if it is a free claim of a turn in `S`. -/
noncomputable def DS (K : Cst) (P : Course (Pr n)) (S : Finset ℕ) (x y : Fin n) : ℝ :=
  ∑ s ∈ S, if s(x, y) ∈ (P s).free then gs K P s else 0

theorem gs_nonneg (K : Cst) (P : Course (Pr n)) (s : ℕ) : 0 ≤ gs K P s := by unfold gs gw; positivity

theorem DS_nonneg (K : Cst) (P : Course (Pr n)) (S : Finset ℕ) (x y : Fin n) : 0 ≤ DS K P S x y :=
  sum_nonneg fun s _ => by split_ifs <;> simp [gs_nonneg]

theorem DS_mono {S S' : Finset ℕ} (h : S ⊆ S') (x y : Fin n) : DS K P S x y ≤ DS K P S' x y :=
  sum_le_sum_of_subset_of_nonneg h fun s _ _ => by split_ifs <;> simp [gs_nonneg]

open Classical in
theorem DS_le_ite (hB : Basic K P T) {S : Finset ℕ} (hS : S ⊆ range T) (x y : Fin n) :
    DS K P S x y ≤ if ∃ s ∈ S, s(x, y) ∈ (P s).free then K.C₀ else 0 := by
  split_ifs with h
  · obtain ⟨s, hs, h⟩ := h
    have hsT := mem_range.1 (hS hs)
    have : DS K P S x y = gs K P s := by
      unfold DS
      rw [sum_eq_single_of_mem s hs, ite_eq_left h]
      intro s' hs' hne
      rw [ite_eq_right]
      intro h'
      have hsT' := mem_range.1 (hS hs')
      exact hne (closed_once hB hsT' hsT (free_closed hB hsT' h') (free_closed hB hsT h))
    rw [this]; exact hB.gs_le s hsT
  · push Not at h
    exact (sum_eq_zero fun s hs => ite_eq_right (h s hs)).le

theorem DS_le (hB : Basic K P T) {S : Finset ℕ} (hS : S ⊆ range T) (x y : Fin n) : DS K P S x y ≤ K.C₀ := by
  classical
  refine (DS_le_ite hB hS x y).trans ?_
  split_ifs
  · exact le_rfl
  · exact (C₀_pos K).le

open Classical in
theorem DS_le_add (hB : Basic K P T) {S : Finset ℕ} (S' : Finset ℕ) (hS : S ⊆ range T) (x y : Fin n) :
    DS K P S x y ≤ DS K P S' x y + if ∃ s ∈ S \ S', s(x, y) ∈ (P s).free then K.C₀ else 0 := by
  have h1 : DS K P S x y ≤ DS K P (S' ∪ (S \ S')) x y :=
    DS_mono (fun s hs => by by_cases h : s ∈ S' <;> simp [h, hs]) x y
  have h2 : DS K P (S' ∪ (S \ S')) x y = DS K P S' x y + DS K P (S \ S') x y := sum_union disjoint_sdiff
  have h3 := DS_le_ite hB (sdiff_subset.trans hS : S \ S' ⊆ range T) x y
  linarith

theorem Dt_eq (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : Dt K P t x y = DS K P (range t) x y := rfl

theorem Dle_eq (K : Cst) (R : ℕ) (P : Course (Pr n)) (T i : ℕ) (x y : Fin n) :
    Dle K R P T i x y = DS K P ((range T).filter fun s => cl K R P s x ≤ i) x y := by
  unfold Dle DS
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h1 : s(x, y) ∈ (P s).free <;> by_cases h2 : cl K R P s x ≤ i <;> simp [h1, h2]

theorem Dij_eq (K : Cst) (R : ℕ) (P : Course (Pr n)) (T i j : ℕ) (x y : Fin n) :
    Dij K R P T i j x y = DS K P ((range T).filter fun s => cl K R P s x = i ∧ cl K R P s y = j) x y := by
  unfold Dij DS
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h1 : s(x, y) ∈ (P s).free <;> by_cases h2 : cl K R P s x = i ∧ cl K R P s y = j <;> simp [h1, h2]

theorem Dij_nonneg (K : Cst) (R : ℕ) (P : Course (Pr n)) (T i j : ℕ) (x y : Fin n) : 0 ≤ Dij K R P T i j x y := by
  rw [Dij_eq]; exact DS_nonneg _ _ _ _ _

theorem Dle_nonneg (K : Cst) (R : ℕ) (P : Course (Pr n)) (T i : ℕ) (x y : Fin n) : 0 ≤ Dle K R P T i x y := by
  rw [Dle_eq]; exact DS_nonneg _ _ _ _ _

theorem Dt_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ Dt K P t x y := by
  rw [Dt_eq]; exact DS_nonneg _ _ _ _ _

theorem Dij_le (hB : Basic K P T) (R i j : ℕ) (x y : Fin n) : Dij K R P T i j x y ≤ K.C₀ := by
  rw [Dij_eq]; exact DS_le hB (filter_subset _ _) _ _

theorem Dle_le (hB : Basic K P T) (R i : ℕ) (x y : Fin n) : Dle K R P T i x y ≤ K.C₀ := by
  rw [Dle_eq]; exact DS_le hB (filter_subset _ _) _ _

theorem Dt_le (hB : Basic K P T) {t : ℕ} (ht : t ≤ T) (x y : Fin n) : Dt K P t x y ≤ K.C₀ := by
  rw [Dt_eq]; exact DS_le hB (range_subset_range.2 ht) _ _

/-- `D^{≤i} = ∑_{i' ≤ i} ∑_j D^{i'j}`. -/
theorem sum_Dij (hB : Basic K P T) (Z : Str) (i : ℕ) (x y : Fin n) :
    ∑ i' ∈ Icc 1 i, ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i' j x y = Dle K Z.R P T i x y := by
  unfold Dij Dle
  simp only [sum_comm (t := range T)]
  refine sum_congr rfl fun s hs => ?_
  have hsT := (mem_range.1 hs).le
  by_cases h1 : s(x, y) ∈ (P s).free
  · simp only [h1, true_and]
    have h2 : ∀ i', ∑ j ∈ Icc 1 (Z.N K), (if cl K Z.R P s x = i' ∧ cl K Z.R P s y = j then gs K P s else 0)
        = if cl K Z.R P s x = i' then gs K P s else 0 := by
      intro i'
      by_cases h : cl K Z.R P s x = i'
      · simp only [h, true_and, ite_true]
        rw [sum_ite_eq, ite_eq_left (cl_mem hB Z hsT y)]
      · simp [h]
    simp only [h2]
    rw [sum_ite_eq]
    have := one_le_cl K Z.R P s x
    by_cases h : cl K Z.R P s x ≤ i
    · rw [ite_eq_left (mem_Icc.2 ⟨this, h⟩), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (mem_Icc.1 h').2), ite_eq_right h]
  · simp [h1]

theorem sum_Dij_le (hB : Basic K P T) (Z : Str) (i : ℕ) (x y : Fin n) :
    ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i j x y ≤ K.C₀ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine le_trans (le_of_eq (sum_eq_zero fun j _ => ?_)) (C₀_pos K).le
    unfold Dij
    refine sum_eq_zero fun s _ => ite_eq_right ?_
    have := one_le_cl K Z.R P s x
    omega
  · refine le_trans ?_ (Dle_le hB Z.R i x y)
    rw [← sum_Dij hB Z]
    exact single_le_sum (f := fun i' => ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i' j x y)
      (fun i' _ => sum_nonneg fun j _ => Dij_nonneg _ _ _ _ _ _ _ _) (mem_Icc.2 ⟨hi, le_rfl⟩)

theorem Dle_zero (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x y : Fin n) : Dle K R P T 0 x y = 0 := by
  refine sum_eq_zero fun s _ => ite_eq_right ?_
  have := one_le_cl K R P s x
  omega

theorem Dle_step (hB : Basic K P T) (R i : ℕ) (x y : Fin n) :
    Dle K R P T i x y - Dle K R P T (i - 1) x y ≤ if y ∈ strip K R P T x i then K.C₀ else 0 := by
  classical
  rw [Dle_eq, Dle_eq]
  have h := DS_le_add hB ((range T).filter fun s => cl K R P s x ≤ i - 1)
    (filter_subset (fun s => cl K R P s x ≤ i) (range T)) x y
  refine (sub_le_iff_le_add'.2 h).trans ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · obtain ⟨s, hs, h3⟩ := h1
    simp only [mem_sdiff, mem_filter, mem_range, not_and] at hs
    refine absurd (mem_filter.2 ⟨mem_univ _, s, hs.1.1, free_closed hB hs.1.1 h3, ?_⟩) h2
    have := hs.2 hs.1.1
    omega
  · exact (C₀_pos K).le
  · exact le_rfl

/-- While the clock of `x` is in the cell `i`, the claims at `x` are between `D^{≤i-1}` and `D^{≤i}`. -/
theorem Dt_le_Dle {R t i : ℕ} (ht : t ≤ T) {x : Fin n} (h : cl K R P t x ≤ i) (y : Fin n) :
    Dt K P t x y ≤ Dle K R P T i x y := by
  rw [Dt_eq, Dle_eq]
  refine DS_mono (fun s hs => ?_) x y
  have hs := mem_range.1 hs
  exact mem_filter.2 ⟨mem_range.2 (hs.trans_le ht), (cl_mono K R P hs.le x).trans h⟩

theorem Dle_le_Dt {R t i : ℕ} {x : Fin n} (h : i ≤ cl K R P t x) (y : Fin n) :
    Dle K R P T (i - 1) x y ≤ Dt K P t x y := by
  rw [Dt_eq, Dle_eq]
  refine DS_mono (fun s hs => ?_) x y
  have hs := (mem_filter.1 hs).2
  by_contra hlt
  have h1 := cl_mono K R P (not_lt.1 fun h' => hlt (mem_range.2 h')) x
  have h2 := one_le_cl K R P s x
  omega

/-! ### The kernel `H` -/

theorem Hi_nonneg (K : Cst) (R : ℕ) (P : Course (Pr n)) (T i : ℕ) (x y : Fin n) : 0 ≤ Hi K R P T i x y := by
  unfold Hi; split_ifs <;> simp

theorem Hi_le_one (K : Cst) (R : ℕ) (P : Course (Pr n)) (T i : ℕ) (x y : Fin n) : Hi K R P T i x y ≤ 1 := by
  unfold Hi; split_ifs <;> simp

theorem Hi_zero (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x y : Fin n) : Hi K R P T 0 x y = 1 := by
  refine ite_eq_right ?_
  rintro ⟨s, -, -, h⟩
  have := one_le_cl K R P s x
  omega

theorem Hi_anti (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x y : Fin n) :
    Antitone fun i => Hi K R P T i x y := by
  intro i j hij
  unfold Hi
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact zero_le_one
  · obtain ⟨s, h3, h4, h5⟩ := h2
    exact absurd ⟨s, h3, h4, h5.trans hij⟩ h1
  · exact le_rfl

theorem Hi_step (R i : ℕ) (x y : Fin n) :
    Hi K R P T (i - 1) x y - Hi K R P T i x y ≤ if y ∈ strip K R P T x i then 1 else 0 := by
  by_cases h3 : y ∈ strip K R P T x i
  · rw [ite_eq_left h3]
    linarith [Hi_le_one K R P T (i - 1) x y, Hi_nonneg K R P T i x y]
  · rw [ite_eq_right h3, sub_nonpos]
    unfold Hi
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact zero_le_one
    · obtain ⟨s, h5, h6, h7⟩ := h2
      refine absurd (mem_filter.2 ⟨mem_univ _, s, h5, h6, ?_⟩) h3
      by_contra h8
      exact h1 ⟨s, h5, h6, by omega⟩
    · exact le_rfl

/-- If `xy` has not been closed up to the cell `i` of `x`, it is open as long as the clock of `x` is in this cell. -/
theorem open_of_Hi {R t i : ℕ} {x y : Fin n} (hxy : x ≠ y) (ht : t ≤ T) (h : cl K R P t x ≤ i)
    (hH : Hi K R P T i x y ≠ 0) : y ∈ Ot P t x := by
  rw [mem_Ot, mem_op]
  refine ⟨mem_board.2 hxy, fun s hs hc => hH ?_⟩
  exact ite_eq_left ⟨s, hs.trans_le ht, hc, (cl_mono K R P hs.le x).trans h⟩

/-! ### The time at which a clock passes a level -/

theorem tauN_le (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (i : ℕ) : tauN K R P T x i ≤ T :=
  Finset.sup_le fun _ ht => Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 ht).1)

theorem le_tauN {R t i : ℕ} (ht : t ≤ T) {x : Fin n} (h : cl K R P t x ≤ i) : t ≤ tauN K R P T x i :=
  le_sup (f := id) (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ht), h⟩)

theorem tauN_zero (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) : tauN K R P T x 0 = 0 := by
  unfold tauN
  rw [filter_eq_empty_iff.2]
  · rfl
  · intro t _ h
    have := one_le_cl K R P t x
    omega

theorem clk_zero (K : Cst) (P : Course (Pr n)) (x : Fin n) : clk K P 0 x = 0 := by
  have h1 : Nt P 0 x = ∅ := by simp [Nt, Nb, redAt]
  have h2 : Ot P 0 x = univ.erase x := by
    ext y
    rw [mem_Ot, mem_op, mem_board]
    simp [eq_comm]
  have h3 : ((univ.erase x).card : ℝ) = n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub x.pos]; simp
  unfold clk
  rw [h1, h2, h3]; simp

theorem cl_tauN {R i : ℕ} (hi : 1 ≤ i) (x : Fin n) : cl K R P (tauN K R P T x i) x ≤ i := by
  have hne : ((range (T + 1)).filter fun t => cl K R P t x ≤ i).Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_range.2 (Nat.succ_pos _), by rw [cl_le_iff hi, clk_zero]; simp⟩⟩
  obtain ⟨t, ht, h⟩ := exists_mem_eq_sup _ hne id
  have : tauN K R P T x i = t := h
  rw [this]; exact (mem_filter.1 ht).2

theorem tauN_mono (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) {i j : ℕ} (h : i ≤ j) :
    tauN K R P T x i ≤ tauN K R P T x j :=
  sup_mono fun _ ht => mem_filter.2 ⟨(mem_filter.1 ht).1, (mem_filter.1 ht).2.trans h⟩

/-- `τ_x(b_{i-1}) ≤ t/(nq)` if the clock of `x` is in the cell `i` at time `t`. -/
theorem tau_le_of_cl {R t : ℕ} {x : Fin n} : tauN K R P T x (cl K R P t x - 1) ≤ t := by
  rcases Nat.eq_or_lt_of_le (one_le_cl K R P t x) with h | h
  · rw [← h, tauN_zero]; exact Nat.zero_le _
  · by_contra hlt
    have h1 := cl_mono K R P (not_le.1 hlt).le x
    have h2 := cl_tauN (K := K) (P := P) (T := T) (R := R) (i := cl K R P t x - 1) (by omega) x
    omega

theorem tau_step (hB : Basic K P T) {R : ℕ} (hR : 0 < R) (hq : 0 < K.q n) (x : Fin n) {i : ℕ} (hi : 1 ≤ i) :
    tau K R P T x i ≤ tau K R P T x (i - 1) + 1 / R + 1 / (n * K.q n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast x.pos
  have hq' : (0 : ℝ) < K.q n := by exact_mod_cast hq
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  set a := tauN K R P T x (i - 1) with ha
  set b := tauN K R P T x i with hb
  unfold tau
  rw [← ha, ← hb]
  have hnq : (0 : ℝ) < n * K.q n := by positivity
  by_cases h : b ≤ a
  · have : (b : ℝ) / (n * K.q n) ≤ a / (n * K.q n) := by gcongr
    have h2 : (0 : ℝ) ≤ 1 / R + 1 / (n * K.q n) := by positivity
    linarith
  · push Not at h
    have hbT : b ≤ T := tauN_le _ _ _ _ _ _
    have h1 : ¬ cl K R P (a + 1) x ≤ i - 1 := fun h' => by
      have := le_tauN (T := T) (by omega) h'
      omega
    have h2 := le_of_cl_eq (R := R) (i := i) hB (h.trans_le hbT : a < T) (x := x)
      (show i ≤ cl K R P (a + 1) x by omega)
    have h3 := (cl_le_iff hi x).1 (cl_tauN (K := K) (P := P) (T := T) (R := R) hi x)
    have h4 := clk_diff K P (show a + 1 ≤ b from h) x
    have h5 : (0 : ℝ) ≤ (((Ot P (a + 1) x).card : ℝ) - (Ot P b x).card) / n :=
      div_nonneg (sub_nonneg.2 (by exact_mod_cast card_le_card (Ot_anti h x))) hn.le
    have h6 : clk K P b x - clk K P (a + 1) x ≤ 1 / R := by
      rw [le_div_iff₀ hR']; linarith
    have h7 : ((b : ℝ) - (a + 1 : ℕ)) / (n * K.q n) = b / (n * K.q n) - a / (n * K.q n) - 1 / (n * K.q n) := by
      push_cast; ring
    linarith

end TriangleGame.SysForAux
