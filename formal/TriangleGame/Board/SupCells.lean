module

public import TriangleGame.Board.Flags

/-!
# Clocks and cells

The facts about the clocks `c_x(t)`, the cells and the kernels `D̃`, `D^{≤i}`, `H^i` that follow from the rules: the
clocks grow, few pairs at `x` are closed while the clock of `x` is in one cell (the strip bound), a pair is claimed at
most once, and the kernels at the time `T` describe the position at a time `t ≤ T`.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {R : ℕ} {P : Course (Pr n)} {T s t : ℕ} {x y k : Fin n}

/-! ### Neighbourhoods -/

theorem sup_mem_Nb {A : Finset (Pr n)} : y ∈ Nb A x ↔ s(x, y) ∈ A := by simp [Nb]

theorem sup_mem_Ot : y ∈ Ot P t x ↔ s(x, y) ∈ op P t := sup_mem_Nb

theorem sup_mem_Nt : y ∈ Nt P t x ↔ s(x, y) ∈ redAt P t := sup_mem_Nb

theorem sup_Nb_mono {A B : Finset (Pr n)} (h : A ⊆ B) (x : Fin n) : Nb A x ⊆ Nb B x := fun _ hy =>
  sup_mem_Nb.2 (h (sup_mem_Nb.1 hy))

theorem sup_Nb_card_le (A : Finset (Pr n)) (x : Fin n) : (Nb A x).card ≤ A.card :=
  card_le_card_of_injOn (fun y => s(x, y)) (fun _ hy => sup_mem_Nb.1 (mem_coe.1 hy))
    fun _ _ _ _ hab => Sym2.congr_right.1 hab

theorem sup_mem_closedAt {e : Pr n} : e ∈ closedAt P t ↔ ∃ s < t, e ∈ insert (P s).m (P s).cl := by
  simp only [closedAt, mem_biUnion, mem_range]

theorem sup_op_anti (P : Course (Pr n)) (h : s ≤ t) : op P t ⊆ op P s := by
  intro e he
  rw [op, opn, mem_sdiff, sup_mem_closedAt] at he ⊢
  exact ⟨he.1, fun ⟨u, hu, hue⟩ => he.2 ⟨u, hu.trans_le h, hue⟩⟩

theorem sup_red_mono (P : Course (Pr n)) (h : s ≤ t) : redAt P s ⊆ redAt P t :=
  image_subset_image (range_subset_range.2 h)

theorem sup_Ot_anti (P : Course (Pr n)) (h : s ≤ t) (x : Fin n) : Ot P t x ⊆ Ot P s x :=
  sup_Nb_mono (sup_op_anti P h) x

theorem sup_Nt_mono (P : Course (Pr n)) (h : s ≤ t) (x : Fin n) : Nt P s x ⊆ Nt P t x :=
  sup_Nb_mono (sup_red_mono P h) x

theorem sup_board {x y : Fin n} : s(x, y) ∈ Erdos778.boardEdges n ↔ x ≠ y := by
  simp [Erdos778.boardEdges]

/-- `xy` is open at time `t` iff it was not closed in a turn before `t`. -/
theorem sup_mem_Ot' : y ∈ Ot P t x ↔ x ≠ y ∧ ∀ s < t, s(x, y) ∉ insert (P s).m (P s).cl := by
  rw [sup_mem_Ot, op, opn, mem_sdiff, sup_board, sup_mem_closedAt]
  simp only [not_exists, not_and]

theorem sup_Ot_card_le (P : Course (Pr n)) (t : ℕ) (x : Fin n) : (Ot P t x).card + 1 ≤ n := by
  have h : Ot P t x ⊆ univ.erase x := fun y hy => by
    simp only [mem_erase, mem_univ, and_true]
    exact fun h => (sup_mem_Ot'.1 hy).1 h.symm
  have h1 := card_le_card h
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at h1
  have := x.pos
  omega

/-! ### The numbers `q` and `R` -/

theorem sup_n_pos (x : Fin n) : (0 : ℝ) < n := Nat.cast_pos.2 x.pos

theorem sup_q_pos (K : Cst) (hn : 0 < n) : (0 : ℝ) < K.q n := by
  refine Nat.cast_pos.2 (Nat.ceil_pos.2 (Real.sqrt_pos.2 ?_))
  have := K.β_gt
  positivity

theorem sup_C₀_pos (K : Cst) : 0 < K.C₀ := by
  have := K.β_gt; have := K.η_pos
  unfold Cst.C₀; positivity

/-! ### The clock -/

/-- The clock grows by at least `1/(nq)` per turn. -/
theorem sup_clk_add_le (K : Cst) (P : Course (Pr n)) (h : s ≤ t) (x : Fin n) :
    clk K P s x + ((t : ℝ) - s) / (n * K.q n) ≤ clk K P t x := by
  have hq := sup_q_pos K x.pos
  have hn := sup_n_pos x
  have h1 : ((Nt P s x).card : ℝ) / K.q n ≤ (Nt P t x).card / K.q n := by
    gcongr; exact sup_Nt_mono P h x
  have h2 : ((n : ℝ) - 1 - (Ot P s x).card) / n ≤ ((n : ℝ) - 1 - (Ot P t x).card) / n := by
    gcongr; exact sup_Ot_anti P h x
  have h3 : (s : ℝ) / (n * K.q n) + ((t : ℝ) - s) / (n * K.q n) = t / (n * K.q n) := by
    rw [← add_div]; ring_nf
  unfold clk
  linarith

theorem sup_clk_mono (K : Cst) (P : Course (Pr n)) (h : s ≤ t) (x : Fin n) : clk K P s x ≤ clk K P t x := by
  have h1 := sup_clk_add_le K P h x
  have h2 : (0 : ℝ) ≤ ((t : ℝ) - s) / (n * K.q n) := by
    have : (s : ℝ) ≤ t := Nat.cast_le.2 h
    have := sub_nonneg.2 this
    positivity
  linarith

/-- The clock counts the closed pairs. -/
theorem sup_card_le_clk (K : Cst) (P : Course (Pr n)) (h : s ≤ t) (x : Fin n) :
    ((Ot P s x \ Ot P t x).card : ℝ) ≤ n * (clk K P t x - clk K P s x) := by
  have hq := sup_q_pos K x.pos
  have hn := sup_n_pos x
  have h1 : ((Nt P s x).card : ℝ) / K.q n ≤ (Nt P t x).card / K.q n := by
    gcongr; exact sup_Nt_mono P h x
  have h2 : (s : ℝ) / (n * K.q n) ≤ t / (n * K.q n) := by gcongr
  have h3 : ((Ot P s x \ Ot P t x).card : ℝ) = (Ot P s x).card - (Ot P t x).card := by
    rw [card_sdiff_of_subset (sup_Ot_anti P h x), Nat.cast_sub (card_le_card (sup_Ot_anti P h x))]
  have h4 : n * (((n : ℝ) - 1 - (Ot P t x).card) / n - ((n : ℝ) - 1 - (Ot P s x).card) / n) =
      (Ot P s x).card - (Ot P t x).card := by
    field_simp; ring
  rw [h3, ← h4]
  refine mul_le_mul_of_nonneg_left ?_ hn.le
  unfold clk
  linarith

/-! ### Cells -/

theorem sup_one_le_cl (K : Cst) (R : ℕ) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : 1 ≤ cl K R P t x :=
  le_max_left _ _

theorem sup_cl_le_iff {i : ℕ} (hi : 1 ≤ i) : cl K R P t x ≤ i ↔ R * clk K P t x ≤ i := by
  rw [cl, cellOf, max_le_iff, Nat.ceil_le]
  exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩

theorem sup_cl_mono (K : Cst) (R : ℕ) (P : Course (Pr n)) (h : s ≤ t) (x : Fin n) :
    cl K R P s x ≤ cl K R P t x := by
  refine (sup_cl_le_iff (sup_one_le_cl K R P t x)).2 ?_
  refine le_trans ?_ ((sup_cl_le_iff (sup_one_le_cl K R P t x)).1 le_rfl)
  exact mul_le_mul_of_nonneg_left (sup_clk_mono K P h x) (Nat.cast_nonneg R)

/-- The clock in the cell `i` is at most `i/R`. -/
theorem sup_clk_le_of_cl (hR : 0 < R) {i : ℕ} (h : cl K R P t x ≤ i) : clk K P t x ≤ i / R := by
  have h1 := (sup_cl_le_iff ((sup_one_le_cl K R P t x).trans h)).1 h
  rw [le_div_iff₀ (Nat.cast_pos.2 hR)]
  linarith

theorem sup_cl_le_of_clk (hR : 0 < R) {i : ℕ} (hi : 1 ≤ i) (h : clk K P t x ≤ i / R) : cl K R P t x ≤ i := by
  rw [sup_cl_le_iff hi]
  rw [le_div_iff₀ (Nat.cast_pos.2 hR)] at h
  linarith

/-- The clock in the cell `i ≥ 2` is larger than `(i-1)/R`. -/
theorem sup_lt_clk_of_cl (hR : 0 < R) {i : ℕ} (h2 : 2 ≤ i) (h : i ≤ cl K R P t x) :
    ((i : ℝ) - 1) / R < clk K P t x := by
  by_contra h1
  rw [not_lt] at h1
  have h3 : cl K R P t x ≤ i - 1 := by
    refine sup_cl_le_of_clk hR (by omega) ?_
    rwa [Nat.cast_sub (by omega), Nat.cast_one]
  omega

theorem sup_le_clk_of_cl (h : Basic0 K P T) (ht : t ≤ T) (hR : 0 < R) {i : ℕ} (hi : i ≤ cl K R P t x) :
    ((i : ℝ) - 1) / R ≤ clk K P t x := by
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · have h3 : ((i : ℝ) - 1) / R ≤ 0 := by
      have : (i : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 h2
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg R)
    exact h3.trans (h.clk_nonneg t ht x)
  · exact (sup_lt_clk_of_cl hR h2 hi).le

/-- There are `N` cells. -/
theorem sup_cl_le_N {Z : Str} (h : Basic0 K P T) (ht : t ≤ T) (x : Fin n) : cl K Z.R P t x ≤ Z.N K := by
  have hR : (0 : ℝ) < Z.R := Nat.cast_pos.2 Z.R_pos
  have hT : 0 < K.T₁ := by have := sup_C₀_pos K; unfold Cst.T₁; positivity
  have hN : 1 ≤ Z.N K := Nat.ceil_pos.2 (by positivity)
  rw [sup_cl_le_iff hN]
  refine le_trans ?_ (Nat.le_ceil _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h.clk_le t ht x) hR.le

theorem sup_cl_mem {Z : Str} (h : Basic0 K P T) (ht : t ≤ T) (x : Fin n) :
    cl K Z.R P t x ∈ Icc 1 (Z.N K) :=
  mem_Icc.2 ⟨sup_one_le_cl K Z.R P t x, sup_cl_le_N h ht x⟩

/-! ### The passage times -/

theorem sup_tauN_le (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (i : ℕ) : tauN K R P T x i ≤ T := by
  refine Finset.sup_le fun t ht => ?_
  exact Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 ht).1)

theorem sup_le_tauN {i : ℕ} (ht : t ≤ T) (h : cl K R P t x ≤ i) : t ≤ tauN K R P T x i :=
  Finset.le_sup (f := id) (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ht), h⟩)

theorem sup_clk_zero (P : Course (Pr n)) (x : Fin n) : clk K P 0 x = 0 := by
  have h1 : Nt P 0 x = ∅ := by
    ext y; simp [sup_mem_Nt, redAt]
  have h2 : Ot P 0 x = univ.erase x := by
    ext y; simp [sup_mem_Ot', eq_comm]
  have hn := sup_n_pos x
  have h3 : ((univ.erase x).card : ℝ) = n - 1 := by
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, Nat.cast_sub x.pos, Nat.cast_one]
  unfold clk
  rw [h1, h2, h3]; simp

/-- At the passage time the clock is still in one of the first `i` cells. -/
theorem sup_cl_tauN (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) {i : ℕ} (hi : 1 ≤ i) :
    cl K R P (tauN K R P T x i) x ≤ i := by
  have h0 : (0 : ℕ) ∈ (range (T + 1)).filter fun t => cl K R P t x ≤ i := by
    refine mem_filter.2 ⟨mem_range.2 (Nat.succ_pos T), ?_⟩
    rw [sup_cl_le_iff hi, sup_clk_zero]
    simp
  obtain ⟨t, ht, h1⟩ := exists_mem_eq_sup _ ⟨0, h0⟩ (id : ℕ → ℕ)
  have h2 := (mem_filter.1 ht).2
  rw [tauN, h1]
  exact h2

/-- For the times up to `T`: the clock is in the first `i` cells iff the passage time is not over. -/
theorem sup_cl_le_iff_tauN {i : ℕ} (hi : 1 ≤ i) (ht : t ≤ T) : cl K R P t x ≤ i ↔ t ≤ tauN K R P T x i :=
  ⟨sup_le_tauN ht, fun h => (sup_cl_mono K R P h x).trans (sup_cl_tauN K R P T x hi)⟩

theorem sup_tauN_mono (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) {i j : ℕ} (h : i ≤ j) :
    tauN K R P T x i ≤ tauN K R P T x j :=
  Finset.sup_mono fun t ht => by
    rw [mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.trans h⟩

/-- The time in one cell is at most `1/R + 1/(nq)`. -/
theorem sup_tau_sub_le (hR : 0 < R) {i : ℕ} (hi : 1 ≤ i) :
    tau K R P T x (i + 1) - tau K R P T x i ≤ 1 / R + 1 / (n * K.q n) := by
  have hq := sup_q_pos K x.pos
  have hn := sup_n_pos x
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  set a := tauN K R P T x i with ha
  set b := tauN K R P T x (i + 1) with hb
  have hab : a ≤ b := sup_tauN_mono K R P T x (Nat.le_succ i)
  unfold tau
  rw [← ha, ← hb, ← sub_div]
  rcases hab.eq_or_lt with h | h
  · rw [h, sub_self, zero_div]; positivity
  · have hbT : b ≤ T := sup_tauN_le K R P T x (i + 1)
    have h1 : i + 1 ≤ cl K R P (a + 1) x := by
      by_contra h2
      have := sup_le_tauN (K := K) (R := R) (P := P) (x := x) (i := i) ((Nat.succ_le_of_lt h).trans hbT)
        (by omega : cl K R P (a + 1) x ≤ i)
      omega
    have h2 := sup_lt_clk_of_cl hR (by omega) h1
    have h3 := sup_clk_le_of_cl hR (sup_cl_tauN K R P T x (by omega : 1 ≤ i + 1))
    rw [← hb] at h3
    have h4 := sup_clk_add_le K P (Nat.succ_le_of_lt h) x
    push_cast at h2 h3 h4
    have h5 : ((b : ℝ) - a) / (n * K.q n) = (b - (a + 1)) / (n * K.q n) + 1 / (n * K.q n) := by
      rw [← add_div]; ring_nf
    have h6 : ((i : ℝ) + 1) / R = (i + 1 - 1) / R + 1 / R := by rw [← add_div]; ring_nf
    rw [h5]
    linarith

theorem sup_tau_nonneg (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (i : ℕ) :
    0 ≤ tau K R P T x i := by unfold tau; positivity

/-- The first cell lasts at most `1/R`. -/
theorem sup_tau_one_le (hR : 0 < R) : tau K R P T x 1 ≤ 1 / R := by
  have h1 := sup_clk_le_of_cl hR (sup_cl_tauN K R P T x le_rfl)
  have h2 := sup_clk_add_le K P (Nat.zero_le (tauN K R P T x 1)) x
  rw [sup_clk_zero] at h2
  unfold tau
  push_cast at h1 h2
  rw [zero_add, sub_zero] at h2
  exact h2.trans h1

/-! ### Every pair is closed at most once -/

theorem sup_closed_mem_op (h : Legal (Erdos778.boardEdges n) P T) {e : Pr n} (hs : s < T)
    (he : e ∈ insert (P s).m (P s).cl) : e ∈ op P s := by
  rcases mem_insert.1 he with rfl | h1
  · exact h.maker_mem s hs
  · exact mem_of_mem_erase (h.cl_sub s hs h1)

/-- A pair is closed in only one turn. -/
theorem sup_closed_once (h : Legal (Erdos778.boardEdges n) P T) {e : Pr n} (hs : s < T) (ht : t < T)
    (he : e ∈ insert (P s).m (P s).cl) (he' : e ∈ insert (P t).m (P t).cl) : s = t := by
  by_contra hne
  wlog hst : s < t generalizing s t
  · exact this ht hs he' he (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hst) (Ne.symm hne))
  have h1 := sup_closed_mem_op h ht he'
  rw [op, opn, mem_sdiff, sup_mem_closedAt] at h1
  exact h1.2 ⟨s, hst, he⟩

theorem sup_free_sub_closed (h : Legal (Erdos778.boardEdges n) P T) (hs : s < T) :
    (P s).free ⊆ insert (P s).m (P s).cl := (h.free_sub s hs).trans (subset_insert _ _)

theorem sup_free_once (h : Legal (Erdos778.boardEdges n) P T) {e : Pr n} (hs : s < T) (ht : t < T)
    (he : e ∈ (P s).free) (he' : e ∈ (P t).free) : s = t :=
  sup_closed_once h hs ht (sup_free_sub_closed h hs he) (sup_free_sub_closed h ht he')

/-- A sum over the claims of a pair has at most one term. -/
theorem sup_sum_free_eq (h : Legal (Erdos778.boardEdges n) P T) (ht : t ≤ T) {e : Pr n} (hs : s < t)
    (he : e ∈ (P s).free) (p : ℕ → Prop) [DecidablePred p] (g : ℕ → ℝ) :
    ∑ u ∈ range t, (if e ∈ (P u).free ∧ p u then g u else 0) = if p s then g s else 0 := by
  rw [sum_eq_single s]
  · simp [he]
  · intro u hu hus
    exact ite_eq_right fun h1 => hus (sup_free_once h ((mem_range.1 hu).trans_le ht) (hs.trans_le ht) h1.1 he)
  · exact fun h1 => absurd (mem_range.2 hs) h1

theorem sup_sum_free_mem (h : Basic0 K P T) (ht : t ≤ T) (e : Pr n) (p : ℕ → Prop) [DecidablePred p] :
    0 ≤ ∑ u ∈ range t, (if e ∈ (P u).free ∧ p u then gs K P u else 0) ∧
      ∑ u ∈ range t, (if e ∈ (P u).free ∧ p u then gs K P u else 0) ≤ K.C₀ := by
  by_cases h1 : ∃ s < t, e ∈ (P s).free
  · obtain ⟨s, hs, he⟩ := h1
    rw [sup_sum_free_eq h.legal ht hs he]
    split_ifs
    · exact ⟨(h.gs_pos s (hs.trans_le ht)).le, h.gs_le s (hs.trans_le ht)⟩
    · exact ⟨le_rfl, (sup_C₀_pos K).le⟩
  · push Not at h1
    rw [sum_eq_zero fun u hu => ite_eq_right fun h2 => h1 u (mem_range.1 hu) h2.1]
    exact ⟨le_rfl, (sup_C₀_pos K).le⟩

theorem sup_Dt_eq (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) :
    Dt K P t x y = ∑ u ∈ range t, if s(x, y) ∈ (P u).free ∧ True then gs K P u else 0 := by
  simp only [Dt, and_true]

theorem sup_Dt_nonneg (h : Basic0 K P T) (ht : t ≤ T) (x y : Fin n) : 0 ≤ Dt K P t x y := by
  rw [sup_Dt_eq]; exact (sup_sum_free_mem h ht s(x, y) fun _ => True).1

theorem sup_Dt_le (h : Basic0 K P T) (ht : t ≤ T) (x y : Fin n) : Dt K P t x y ≤ K.C₀ := by
  rw [sup_Dt_eq]; exact (sup_sum_free_mem h ht s(x, y) fun _ => True).2

theorem sup_Dle_nonneg (h : Basic0 K P T) (ht : t ≤ T) (i : ℕ) (x y : Fin n) : 0 ≤ Dle K R P t i x y :=
  (sup_sum_free_mem h ht s(x, y) fun u => cl K R P u x ≤ i).1

theorem sup_Dle_le (h : Basic0 K P T) (ht : t ≤ T) (i : ℕ) (x y : Fin n) : Dle K R P t i x y ≤ K.C₀ :=
  (sup_sum_free_mem h ht s(x, y) fun u => cl K R P u x ≤ i).2

theorem sup_Dij_nonneg (h : Basic0 K P T) (ht : t ≤ T) (i j : ℕ) (x y : Fin n) : 0 ≤ Dij K R P t i j x y :=
  (sup_sum_free_mem h ht s(x, y) fun u => cl K R P u x = i ∧ cl K R P u y = j).1

theorem sup_Dij_le (h : Basic0 K P T) (ht : t ≤ T) (i j : ℕ) (x y : Fin n) : Dij K R P t i j x y ≤ K.C₀ :=
  (sup_sum_free_mem h ht s(x, y) fun u => cl K R P u x = i ∧ cl K R P u y = j).2

theorem sup_Dt_comm (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : Dt K P t x y = Dt K P t y x := by
  simp only [Dt, Sym2.eq_swap]

theorem sup_Dij_comm (K : Cst) (R : ℕ) (P : Course (Pr n)) (t i j : ℕ) (x y : Fin n) :
    Dij K R P t i j x y = Dij K R P t j i y x := by
  unfold Dij
  refine sum_congr rfl fun u _ => ?_
  rw [Sym2.eq_swap (a := y) (b := x)]
  exact if_congr (and_congr_right fun _ => and_comm) rfl rfl

theorem sup_Dt_mono (h : Basic0 K P T) (hst : s ≤ t) (ht : t ≤ T) (x y : Fin n) :
    Dt K P s x y ≤ Dt K P t x y := by
  refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hst) fun u hu _ => ?_
  split_ifs
  · exact (h.gs_pos u ((mem_range.1 hu).trans_le ht)).le
  · exact le_rfl

/-- `D^{≤i} = ∑_{i' ≤ i} ∑_j D^{i'j}`. -/
theorem sup_Dle_eq_sum {Z : Str} (h : Basic0 K P T) (ht : t ≤ T) (i : ℕ) (x y : Fin n) :
    Dle K Z.R P t i x y = ∑ i' ∈ Icc 1 i, ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P t i' j x y := by
  unfold Dle Dij
  simp_rw [sum_comm (s := Icc 1 (Z.N K)) (t := range t)]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have hu' : u ≤ T := (mem_range.1 hu).le.trans ht
  by_cases h1 : s(x, y) ∈ (P u).free
  · simp only [h1, true_and]
    have h2 : ∀ i', ∑ j ∈ Icc 1 (Z.N K), (if cl K Z.R P u x = i' ∧ cl K Z.R P u y = j then gs K P u else 0) =
        if cl K Z.R P u x = i' then gs K P u else 0 := by
      intro i'
      by_cases h3 : cl K Z.R P u x = i'
      · simp only [h3, true_and, ite_true]
        rw [sum_ite_eq, ite_eq_left (sup_cl_mem h hu' y)]
      · simp [h3]
    simp_rw [h2]
    rw [sum_ite_eq]
    exact if_congr (by rw [mem_Icc]; exact ⟨fun h => ⟨sup_one_le_cl K Z.R P u x, h⟩, fun h => h.2⟩) rfl rfl
  · simp [h1]

theorem sup_Hi_nonneg (K : Cst) (R : ℕ) (P : Course (Pr n)) (t i : ℕ) (x y : Fin n) : 0 ≤ Hi K R P t i x y := by
  unfold Hi; split_ifs <;> norm_num

theorem sup_Hi_le_one (K : Cst) (R : ℕ) (P : Course (Pr n)) (t i : ℕ) (x y : Fin n) : Hi K R P t i x y ≤ 1 := by
  unfold Hi; split_ifs <;> norm_num

theorem sup_Hi_anti (K : Cst) (R : ℕ) (P : Course (Pr n)) (t : ℕ) {i j : ℕ} (h : i ≤ j) (x y : Fin n) :
    Hi K R P t j x y ≤ Hi K R P t i x y := by
  by_cases h1 : ∃ s < t, s(x, y) ∈ insert (P s).m (P s).cl ∧ cl K R P s x ≤ i
  · obtain ⟨s, hs, h2, h3⟩ := h1
    have h4 : Hi K R P t j x y = 0 := ite_eq_left ⟨s, hs, h2, h3.trans h⟩
    rw [h4]; exact sup_Hi_nonneg K R P t i x y
  · have h4 : Hi K R P t i x y = 1 := ite_eq_right h1
    rw [h4]; exact sup_Hi_le_one K R P t j x y

/-! ### The strip bound -/

open Classical in
/-- The `y` for which `xy` is closed in a turn before `T` with a property `p`. -/
noncomputable def supStrip (P : Course (Pr n)) (T : ℕ) (x : Fin n) (p : ℕ → Prop) : Finset (Fin n) :=
  univ.filter fun y => ∃ s < T, p s ∧ s(x, y) ∈ insert (P s).m (P s).cl

theorem sup_mem_strip {p : ℕ → Prop} :
    y ∈ supStrip P T x p ↔ ∃ s < T, p s ∧ s(x, y) ∈ insert (P s).m (P s).cl := by
  classical
  rw [supStrip, mem_filter]
  exact and_iff_right (mem_univ y)

/-- The strip bound (`B:strip`): at most `(b - a) n + 3 q` pairs at `x` are closed while the clock of `x` is between
`a` and `b`. -/
theorem sup_strip (h : Basic K P T) (x : Fin n) {a b : ℝ} (hab : a ≤ b) {p : ℕ → Prop}
    (hp : ∀ s < T, p s → a ≤ clk K P s x ∧ clk K P s x ≤ b) :
    ((supStrip P T x p).card : ℝ) ≤ (b - a) * n + 3 * K.q n := by
  classical
  have hn := sup_n_pos x
  have hq := sup_q_pos K x.pos
  set A := (range T).filter p with hA
  rcases A.eq_empty_or_nonempty with h0 | h0
  · have h1 : supStrip P T x p = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨s, hs, hps, _⟩ := sup_mem_strip.1 hy
      have : s ∈ A := mem_filter.2 ⟨mem_range.2 hs, hps⟩
      rw [h0] at this
      exact absurd this (notMem_empty s)
    rw [h1, card_empty, Nat.cast_zero]
    have := sub_nonneg.2 hab
    positivity
  · set s1 := A.min' h0 with hs1
    set s2 := A.max' h0 with hs2
    have h1 : s1 ≤ s2 := A.min'_le_max' h0
    obtain ⟨h1T, h1p⟩ := mem_filter.1 (A.min'_mem h0)
    obtain ⟨h2T, h2p⟩ := mem_filter.1 (A.max'_mem h0)
    rw [← hs1] at h1T h1p
    rw [← hs2] at h2T h2p
    rw [mem_range] at h1T h2T
    have hsub : supStrip P T x p ⊆ (Ot P s1 x \ Ot P s2 x) ∪ Nb (insert (P s2).m (P s2).cl) x := by
      intro y hy
      obtain ⟨s, hs, hps, hy1⟩ := sup_mem_strip.1 hy
      have hsA : s ∈ A := mem_filter.2 ⟨mem_range.2 hs, hps⟩
      rcases (A.le_max' s hsA).lt_or_eq with h2 | h2
      · refine mem_union_left _ (mem_sdiff.2 ⟨?_, fun h3 => (sup_mem_Ot'.1 h3).2 s h2 hy1⟩)
        exact sup_Ot_anti P (A.min'_le s hsA) x (sup_mem_Ot.2 (sup_closed_mem_op h.legal hs hy1))
      · refine mem_union_right _ (sup_mem_Nb.2 ?_)
        rw [hs2, ← h2]; exact hy1
    have h3 : ((supStrip P T x p).card : ℝ) ≤ (Ot P s1 x \ Ot P s2 x).card +
        (Nb (insert (P s2).m (P s2).cl) x).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have h4 := sup_card_le_clk K P h1 x
    have h5 : ((Nb (insert (P s2).m (P s2).cl) x).card : ℝ) ≤ 3 * K.q n :=
      le_trans (Nat.cast_le.2 (sup_Nb_card_le _ x)) (h.closed_card s2 h2T)
    have h6 : n * (clk K P s2 x - clk K P s1 x) ≤ (b - a) * n := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hn.le
      linarith [(hp s1 h1T h1p).1, (hp s2 h2T h2p).2]
    linarith

/-- The strip bound for one cell: at most `n/R + 3q` pairs at `x` are closed while the clock of `x` is in the
cell `i`. -/
theorem sup_strip_cell (h : Basic K P T) (hR : 0 < R) (x : Fin n) (i : ℕ) :
    ((supStrip P T x fun s => cl K R P s x = i).card : ℝ) ≤ n / R + 3 * K.q n := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have h1 := sup_strip h x (a := ((i : ℝ) - 1) / R) (b := i / R) (by gcongr; linarith)
    (p := fun s => cl K R P s x = i) fun s hs hi =>
      ⟨sup_le_clk_of_cl h.toBasic0 hs.le hR hi.ge, sup_clk_le_of_cl hR hi.le⟩
  have h2 : ((i : ℝ) / R - (i - 1) / R) * n = n / R := by field_simp; ring
  rwa [h2] at h1

/-! ### The kernels at the time `T` and the position at the time `t` -/

/-- `D̃_t(x,y) ≤ D^{≤i}(x,y)` if the clock of `x` is in the cell `i` at time `t`. -/
theorem sup_Dt_le_Dle (h : Basic0 K P T) (ht : t ≤ T) {i : ℕ} (hi : cl K R P t x ≤ i) (y : Fin n) :
    Dt K P t x y ≤ Dle K R P T i x y := by
  unfold Dt Dle
  refine le_trans (sum_le_sum (s := range t)
    (g := fun u => if s(x, y) ∈ (P u).free ∧ cl K R P u x ≤ i then gs K P u else 0) fun u hu => ?_)
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ht) fun u hu _ => ?_)
  · have h1 : cl K R P u x ≤ i := (sup_cl_mono K R P (mem_range.1 hu).le x).trans hi
    simp only [h1, and_true]
    exact le_rfl
  · split_ifs
    · exact (h.gs_pos u (mem_range.1 hu)).le
    · exact le_rfl

/-- `D̃_t(x,y) = D^{≤i}(x,y)` if the clock of `x` is in the cell `i` at time `t`, unless `xy` is closed later while
the clock is still in this cell. -/
theorem sup_Dt_eq_Dle (ht : t ≤ T) (hy : y ∉ supStrip P T x fun s => cl K R P s x = cl K R P t x)
    (h : Legal (Erdos778.boardEdges n) P T) : Dt K P t x y = Dle K R P T (cl K R P t x) x y := by
  unfold Dt Dle
  rw [← sum_range_add_sum_Ico _ ht]
  have h1 : ∑ u ∈ Ico t T, (if s(x, y) ∈ (P u).free ∧ cl K R P u x ≤ cl K R P t x then gs K P u else 0) = 0 := by
    refine sum_eq_zero fun u hu => ite_eq_right fun h2 => hy ?_
    obtain ⟨hu1, hu2⟩ := mem_Ico.1 hu
    exact sup_mem_strip.2 ⟨u, hu2, le_antisymm h2.2 (sup_cl_mono K R P hu1 x), sup_free_sub_closed h hu2 h2.1⟩
  rw [h1, add_zero]
  refine sum_congr rfl fun u hu => ?_
  simp only [sup_cl_mono K R P (mem_range.1 hu).le x, and_true]

/-- `H^i(x,y) ≤ 1[y ∈ O_t(x)]` if the clock of `x` is in one of the first `i` cells at time `t`. -/
theorem sup_mem_Ot_of_Hi (ht : t ≤ T) {i : ℕ} (hi : cl K R P t x ≤ i) (hxy : x ≠ y)
    (hH : Hi K R P T i x y ≠ 0) : y ∈ Ot P t x := by
  refine sup_mem_Ot'.2 ⟨hxy, fun s hs h1 => hH (ite_eq_left ?_)⟩
  exact ⟨s, hs.trans_le ht, h1, (sup_cl_mono K R P hs.le x).trans hi⟩

/-- `H^i(x,y) = 1[y ∈ O_t(x)]` if the clock of `x` is in the cell `i` at time `t`, unless `xy` is closed later while
the clock is still in this cell. -/
theorem sup_Hi_eq (ht : t ≤ T) (hxy : x ≠ y) (hy : y ∉ supStrip P T x fun s => cl K R P s x = cl K R P t x) :
    Hi K R P T (cl K R P t x) x y = if y ∈ Ot P t x then 1 else 0 := by
  by_cases h1 : y ∈ Ot P t x
  · rw [ite_eq_left h1]
    refine ite_eq_right ?_
    rintro ⟨s, hs, h2, h3⟩
    rcases lt_or_ge s t with h4 | h4
    · exact (sup_mem_Ot'.1 h1).2 s h4 h2
    · exact hy (sup_mem_strip.2 ⟨s, hs, le_antisymm h3 (sup_cl_mono K R P h4 x), h2⟩)
  · rw [ite_eq_right h1]
    by_contra h2
    exact h1 (sup_mem_Ot_of_Hi ht le_rfl hxy h2)

/-- Formula (5) (`cellS`) of `part2/finite.tex`, for two times: `t` for the claims at `x` and `t'` for the open partners
of `y`. -/
theorem sup_cellS (h : Basic K P T) (hR : 0 < R) {t t' : ℕ} (ht : t ≤ T) (ht' : t' ≤ T) (x y : Fin n) :
    |∑ k ∈ Ot P t' y, Dt K P t x k - ∑ k, Dle K R P T (cl K R P t x) x k * Hi K R P T (cl K R P t' y) y k| ≤
      K.C₀ * (2 * (n / R) + 6 * K.q n + 1) := by
  classical
  have hC := (sup_C₀_pos K).le
  set A := supStrip P T x fun s => cl K R P s x = cl K R P t x with hA
  set B := supStrip P T y fun s => cl K R P s y = cl K R P t' y with hB
  have h1 : ∑ k ∈ Ot P t' y, Dt K P t x k = ∑ k, Dt K P t x k * (if k ∈ Ot P t' y then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, univ_inter]
  rw [h1, ← sum_sub_distrib]
  have h2 : ∀ k ∈ univ, |Dt K P t x k * (if k ∈ Ot P t' y then 1 else 0) -
      Dle K R P T (cl K R P t x) x k * Hi K R P T (cl K R P t' y) y k| ≤
      K.C₀ * ((if k ∈ A then 1 else 0) + (if k ∈ B then 1 else 0) + (if k = y then 1 else 0)) := by
    intro k _
    have hD0 := sup_Dt_nonneg h.toBasic0 ht x k
    have hD1 := sup_Dt_le h.toBasic0 ht x k
    have hE0 := sup_Dle_nonneg (R := R) h.toBasic0 le_rfl (cl K R P t x) x k
    have hE1 := sup_Dle_le (R := R) h.toBasic0 le_rfl (cl K R P t x) x k
    have hH0 := sup_Hi_nonneg K R P T (cl K R P t' y) y k
    have hH1 := sup_Hi_le_one K R P T (cl K R P t' y) y k
    have hO0 : (0 : ℝ) ≤ if k ∈ Ot P t' y then 1 else 0 := by split_ifs <;> norm_num
    have hO1 : (if k ∈ Ot P t' y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    by_cases hk : k ∈ A ∨ k ∈ B ∨ k = y
    · have h3 : |Dt K P t x k * (if k ∈ Ot P t' y then 1 else 0) -
          Dle K R P T (cl K R P t x) x k * Hi K R P T (cl K R P t' y) y k| ≤ K.C₀ := by
        have h5 := mul_le_mul hD1 hO1 hO0 hC
        have h6 := mul_le_mul hE1 hH1 hH0 hC
        have h7 := mul_nonneg hD0 hO0
        have h8 := mul_nonneg hE0 hH0
        rw [abs_le]
        constructor <;> linarith
      refine h3.trans ?_
      have h4 : (1 : ℝ) ≤ (if k ∈ A then 1 else 0) + (if k ∈ B then 1 else 0) + (if k = y then 1 else 0) := by
        have a1 : (0 : ℝ) ≤ if k ∈ A then 1 else 0 := by split_ifs <;> norm_num
        have a2 : (0 : ℝ) ≤ if k ∈ B then 1 else 0 := by split_ifs <;> norm_num
        have a3 : (0 : ℝ) ≤ if k = y then 1 else 0 := by split_ifs <;> norm_num
        rcases hk with hk | hk | hk
        · rw [ite_eq_left hk]; linarith
        · rw [ite_eq_left hk]; linarith
        · rw [ite_eq_left hk]; linarith
      nlinarith
    · push Not at hk
      rw [sup_Dt_eq_Dle ht hk.1 h.legal, sup_Hi_eq ht' (Ne.symm hk.2.2) hk.2.1, sub_self, abs_zero]
      positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h2).trans ?_)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hAc := sup_strip_cell h hR x (cl K R P t x)
  have hBc := sup_strip_cell h hR y (cl K R P t' y)
  rw [← hA] at hAc
  rw [← hB] at hBc
  have e1 : ∑ k, (if k ∈ A then (1 : ℝ) else 0) = A.card := by simp
  have e2 : ∑ k, (if k ∈ B then (1 : ℝ) else 0) = B.card := by simp
  have e3 : ∑ k, (if k = y then (1 : ℝ) else 0) = 1 := by simp
  rw [e1, e2, e3]
  linarith

/-! ### Pairs closed between two times -/

/-- Every pair has two ends. -/
theorem sup_sum_Nb_card_le (A : Finset (Pr n)) : ∑ y, (Nb A y).card ≤ 2 * A.card := by
  classical
  have h1 : ∑ y, (Nb A y).card = ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => s(p.1, p.2) ∈ A).card := by
    simp only [Nb, card_filter, sum_product]
  rw [h1]
  refine card_le_mul_card_image_of_maps_to (f := fun p : Fin n × Fin n => s(p.1, p.2))
    (fun p hp => (mem_filter.1 hp).2) 2 fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    refine le_trans (card_le_card (t := {(a, b), (b, a)}) fun p hp => ?_) card_le_two
    have h2 := (mem_filter.1 hp).2
    rw [Sym2.eq_iff] at h2
    simp only [mem_insert, mem_singleton, Prod.ext_iff]
    exact h2

/-- In the turns `s, …, t - 1` at most `6 q (t - s)` pairs are closed, counted at both ends. -/
theorem sup_sum_closed_le (h : Basic K P T) (hst : s ≤ t) (ht : t ≤ T) :
    ∑ y, ((Ot P s y \ Ot P t y).card : ℝ) ≤ 6 * K.q n * ((t : ℝ) - s) := by
  classical
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have h1 := ih (by omega)
    have h2 : ∀ y, ((Ot P s y \ Ot P (t + 1) y).card : ℝ) ≤ (Ot P s y \ Ot P t y).card +
        (Nb (insert (P t).m (P t).cl) y).card := by
      intro y
      have : Ot P s y \ Ot P (t + 1) y ⊆ (Ot P s y \ Ot P t y) ∪ Nb (insert (P t).m (P t).cl) y := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := mem_sdiff.1 hk
        by_cases hk3 : k ∈ Ot P t y
        · refine mem_union_right _ (sup_mem_Nb.2 ?_)
          by_contra hk4
          refine hk2 (sup_mem_Ot'.2 ⟨(sup_mem_Ot'.1 hk3).1, fun u hu => ?_⟩)
          rcases (Nat.lt_succ_iff.1 hu).lt_or_eq with hu | rfl
          · exact (sup_mem_Ot'.1 hk3).2 u hu
          · exact hk4
        · exact mem_union_left _ (mem_sdiff.2 ⟨hk1, hk3⟩)
      exact_mod_cast (card_le_card this).trans (card_union_le _ _)
    have h3 : ∑ y, ((Nb (insert (P t).m (P t).cl) y).card : ℝ) ≤ 6 * K.q n := by
      have h4 := sup_sum_Nb_card_le (insert (P t).m (P t).cl)
      have h5 := h.closed_card t (by omega)
      have h6 : ∑ y, ((Nb (insert (P t).m (P t).cl) y).card : ℝ) ≤ 2 * (insert (P t).m (P t).cl).card := by
        exact_mod_cast h4
      linarith
    refine (sum_le_sum fun y _ => h2 y).trans ?_
    rw [sum_add_distrib]
    push_cast
    linarith

theorem sup_om_nonneg (P : Course (Pr n)) (s0 T : ℕ) (y : Fin n) : 0 ≤ om P s0 T y := by unfold om; positivity

/-- `∑ ω_y ≤ 6 q (T - s0) / n`. -/
theorem sup_om_sum (h : Basic K P T) {s0 : ℕ} (hs : s0 ≤ T) :
    ∑ y, om P s0 T y ≤ 6 * K.q n * ((T : ℝ) - s0) / n := by
  unfold om
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sup_sum_closed_le h hs le_rfl) (by positivity)

end TriangleGame
