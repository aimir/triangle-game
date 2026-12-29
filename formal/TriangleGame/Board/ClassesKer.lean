module

public import TriangleGame.Board.FK
public import TriangleGame.Board.ClassesUse

/-!
# The kernels `D^{ij}`, `D^{≤i}`, `H^i` and the times `τ` at two times `s0 ≤ T`

Bounds for the kernels, and the change between `s0` and `T`: it happens only at the pairs that are closed in the turns
`s0, …, T - 1`.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-! ### Constants -/

theorem classes_C₀_pos (K : Cst) : 0 < K.C₀ :=
  one_div_pos.2 (mul_pos K.η_pos (by linarith [K.β_gt]))

theorem classes_q_pos (K : Cst) (hn : 0 < n) : 0 < K.q n := by
  have h1 : 0 < K.β * n := mul_pos (by linarith [K.β_gt]) (by exact_mod_cast hn)
  exact Nat.ceil_pos.2 (Real.sqrt_pos.2 h1)

theorem classes_q_sq (K : Cst) (hn : 0 < n) : (K.q n : ℝ) ^ 2 ≤ (2 * K.β + 2) * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ K.β * n := mul_nonneg (by linarith [K.β_gt]) (by positivity)
  have h2 : (K.q n : ℝ) ≤ √(K.β * n) + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have h3 := Real.sq_sqrt h1
  have h4 : (K.q n : ℝ) ^ 2 ≤ (√(K.β * n) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith [sq_nonneg (√(K.β * n) - 1)]

/-! ### The pairs that are closed in a window -/

/-- The pairs that are closed in the turns `a, …, b - 1`. -/
def classes_win (P : Course (Pr n)) (a b : ℕ) : Finset (Pr n) :=
  (Ico a b).biUnion fun s => insert (P s).m (P s).cl

/-- Every pair is counted at most twice in a sum over `x` and `y`. -/
theorem classes_sum_pairs (A : Finset (Pr n)) :
    ∑ x : Fin n, ∑ y : Fin n, (if s(x, y) ∈ A then (1 : ℝ) else 0) ≤ 2 * A.card := by
  have h1 : ∑ x : Fin n, ∑ y : Fin n, (if s(x, y) ∈ A then (1 : ℝ) else 0) =
      ((univ.filter fun p : Fin n × Fin n => s(p.1, p.2) ∈ A).card : ℝ) := by
    rw [← Fintype.sum_prod_type' (f := fun x y => if s(x, y) ∈ A then (1 : ℝ) else 0), sum_boole]
  have h2 : (univ.filter fun p : Fin n × Fin n => s(p.1, p.2) ∈ A).card ≤ 2 * A.card := by
    refine card_le_mul_card_image_of_maps_to (f := fun p : Fin n × Fin n => s(p.1, p.2))
      (fun p hp => (mem_filter.1 hp).2) 2 fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      refine (card_le_card (t := {(a, b), (b, a)}) ?_).trans card_le_two
      rintro ⟨x, y⟩ hp
      have := (mem_filter.1 hp).2
      simp only [Sym2.eq_iff] at this
      simp only [mem_insert, mem_singleton, Prod.mk.injEq]
      exact this
  rw [h1]
  exact_mod_cast h2

theorem classes_win_card {K : Cst} {P : Course (Pr n)} {T : ℕ} (h : Basic K P T) (a : ℕ) :
    ((classes_win P a T).card : ℝ) ≤ (T - a : ℕ) * (3 * K.q n) := by
  have h1 : ((classes_win P a T).card : ℝ) ≤ ∑ s ∈ Ico a T, ((insert (P s).m (P s).cl).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  refine h1.trans ((sum_le_sum fun s hs => h.closed_card s (mem_Ico.1 hs).2).trans (le_of_eq ?_))
  simp

/-- A pair is claimed in at most one turn. -/
theorem classes_unique {B : Finset (Pr n)} {P : Course (Pr n)} {T s s' : ℕ} (h : Legal B P T) (hs : s < T)
    (hs' : s' < T) {e : Pr n} (he : e ∈ (P s).cl) (he' : e ∈ (P s').cl) : s = s' := by
  have key : ∀ a b, a < b → b < T → e ∈ (P a).cl → e ∉ (P b).cl := by
    intro a b hab hb ha hb'
    have h1 := (mem_erase.1 (h.cl_sub b hb hb')).2
    exact (mem_sdiff.1 h1).2 (mem_biUnion.2 ⟨a, mem_range.2 hab, mem_insert_of_mem ha⟩)
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · exact absurd he' (key s s' h1 hs' he)
  · exact h1
  · exact absurd he (key s' s h1 hs he')

/-- The weight that a pair gets in a window: at most one term is not zero. -/
theorem classes_window {B : Finset (Pr n)} {P : Course (Pr n)} {T a : ℕ} (h : Legal B P T) (c : ℕ → Prop)
    [DecidablePred c] {g : ℕ → ℝ} {G : ℝ} (h0 : ∀ s < T, 0 ≤ g s) (hG : ∀ s < T, g s ≤ G) (e : Pr n) :
    |∑ s ∈ Ico a T, if e ∈ (P s).free ∧ c s then g s else 0| ≤ if e ∈ classes_win P a T then G else 0 := by
  have hnn : 0 ≤ ∑ s ∈ Ico a T, if e ∈ (P s).free ∧ c s then g s else 0 := by
    refine sum_nonneg fun s hs => ?_
    split_ifs
    · exact h0 s (mem_Ico.1 hs).2
    · exact le_rfl
  rw [abs_of_nonneg hnn]
  by_cases hex : ∃ s ∈ Ico a T, e ∈ (P s).free
  · obtain ⟨s, hs, hes⟩ := hex
    have hsT := (mem_Ico.1 hs).2
    have h1 : e ∈ classes_win P a T := mem_biUnion.2 ⟨s, hs, mem_insert_of_mem (h.free_sub s hsT hes)⟩
    rw [ite_eq_left h1, sum_eq_single s]
    · split_ifs
      · exact hG s hsT
      · exact (h0 s hsT).trans (hG s hsT)
    · intro s' hs' hne
      rw [ite_eq_right]
      rintro ⟨h2, -⟩
      have hsT' := (mem_Ico.1 hs').2
      exact hne (classes_unique h hsT' hsT (h.free_sub s' hsT' h2) (h.free_sub s hsT hes))
    · exact fun h2 => absurd hs h2
  · rw [sum_eq_zero fun s hs => ite_eq_right fun h2 => hex ⟨s, hs, h2.1⟩]
    split_ifs with h2
    · obtain ⟨s, hs, -⟩ := mem_biUnion.1 h2
      have := (mem_Ico.1 hs).2
      exact (h0 s this).trans (hG s this)
    · exact le_rfl

/-! ### Bounds for the kernels -/

section Kernels

variable {K : Cst} {R : ℕ} {P : Course (Pr n)} {T : ℕ}

theorem classes_Dij_nonneg (h : Basic K P T) {s : ℕ} (hs : s ≤ T) (i j : ℕ) (x y : Fin n) :
    0 ≤ Dij K R P s i j x y := by
  refine sum_nonneg fun t ht => ?_
  split_ifs
  · exact (h.gs_pos t ((mem_range.1 ht).trans_le hs)).le
  · exact le_rfl

theorem classes_Dle_nonneg (h : Basic K P T) {s : ℕ} (hs : s ≤ T) (i : ℕ) (x y : Fin n) :
    0 ≤ Dle K R P s i x y := by
  refine sum_nonneg fun t ht => ?_
  split_ifs
  · exact (h.gs_pos t ((mem_range.1 ht).trans_le hs)).le
  · exact le_rfl

theorem classes_legal_mono {B : Finset (Pr n)} (h : Legal B P T) {s : ℕ} (hs : s ≤ T) : Legal B P s :=
  ⟨fun t ht => h.maker_mem t (ht.trans_le hs), fun t ht => h.free_sub t (ht.trans_le hs),
    fun t ht => h.cl_sub t (ht.trans_le hs)⟩

theorem classes_le_C₀ (h : Basic K P T) {s : ℕ} (hs : s ≤ T) (c : ℕ → Prop) [DecidablePred c] (e : Pr n) :
    ∑ t ∈ range s, (if e ∈ (P t).free ∧ c t then gs K P t else 0) ≤ K.C₀ := by
  have h1 := classes_window (a := 0) (classes_legal_mono h.legal hs) c (g := gs K P) (G := K.C₀)
    (fun t ht => (h.gs_pos t (ht.trans_le hs)).le) (fun t ht => h.gs_le t (ht.trans_le hs)) e
  rw [← range_eq_Ico] at h1
  refine (le_abs_self _).trans (h1.trans ?_)
  split_ifs
  · exact le_rfl
  · exact (classes_C₀_pos K).le

theorem classes_Dij_le (h : Basic K P T) {s : ℕ} (hs : s ≤ T) (i j : ℕ) (x y : Fin n) :
    Dij K R P s i j x y ≤ K.C₀ := classes_le_C₀ h hs (fun t => cl K R P t x = i ∧ cl K R P t y = j) s(x, y)

theorem classes_Dle_le (h : Basic K P T) {s : ℕ} (hs : s ≤ T) (i : ℕ) (x y : Fin n) :
    Dle K R P s i x y ≤ K.C₀ := classes_le_C₀ h hs (fun t => cl K R P t x ≤ i) s(x, y)

theorem classes_Hi_nonneg (K : Cst) (R : ℕ) (P : Course (Pr n)) (s i : ℕ) (x y : Fin n) :
    0 ≤ Hi K R P s i x y := by
  rw [Hi]; split_ifs <;> norm_num

theorem classes_Hi_le (K : Cst) (R : ℕ) (P : Course (Pr n)) (s i : ℕ) (x y : Fin n) : Hi K R P s i x y ≤ 1 := by
  rw [Hi]; split_ifs <;> norm_num

/-- The cells of all clocks have numbers between `1` and `N = ⌈T₁ R⌉`. -/
theorem classes_cl_mem (h : Basic K P T) (hR : 0 < R) {t : ℕ} (ht : t ≤ T) (x : Fin n) :
    cl K R P t x ∈ Icc 1 ⌈K.T₁ * R⌉₊ := by
  have h1 : 0 < K.T₁ := by
    have := classes_C₀_pos K
    rw [Cst.T₁]; linarith
  refine mem_Icc.2 ⟨le_max_left _ _, max_le (Nat.ceil_pos.2 (by positivity)) (Nat.ceil_le_ceil ?_)⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h.clk_le t ht x) (by positivity)

/-- `D^{≤i}` is the sum of the kernels `D^{i'j}` with `i' ≤ i`. -/
theorem classes_Dle_eq (h : Basic K P T) (hR : 0 < R) (i : ℕ) (x y : Fin n) :
    Dle K R P T i x y = ∑ p ∈ Icc 1 i ×ˢ Icc 1 ⌈K.T₁ * R⌉₊, Dij K R P T p.1 p.2 x y := by
  simp only [Dle, Dij]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hx := mem_Icc.1 (classes_cl_mem h hR (mem_range.1 ht).le x)
  have hy := classes_cl_mem h hR (mem_range.1 ht).le y
  by_cases h1 : s(x, y) ∈ (P t).free ∧ cl K R P t x ≤ i
  · rw [ite_eq_left h1, sum_eq_single (cl K R P t x, cl K R P t y)]
    · simp [h1.1]
    · rintro ⟨a, b⟩ - hne
      rw [ite_eq_right]
      rintro ⟨-, h2, h3⟩
      exact hne (by simp only at h2 h3; rw [h2, h3])
    · intro h2
      exact absurd (mem_product.2 ⟨mem_Icc.2 ⟨hx.1, h1.2⟩, hy⟩) h2
  · rw [ite_eq_right h1, sum_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [ite_eq_right]
    rintro ⟨h2, h3, -⟩
    refine h1 ⟨h2, ?_⟩
    rw [h3]
    exact (mem_Icc.1 (mem_product.1 hab).1).2

/-! ### The change of the kernels in a window -/

theorem classes_Dij_change (h : Basic K P T) {s0 : ℕ} (hs : s0 ≤ T) (i j : ℕ) (x y : Fin n) :
    |Dij K R P T i j x y - Dij K R P s0 i j x y| ≤ if s(x, y) ∈ classes_win P s0 T then K.C₀ else 0 := by
  have h1 := classes_window (a := s0) h.legal (fun t => cl K R P t x = i ∧ cl K R P t y = j) (g := gs K P)
    (G := K.C₀) (fun t ht => (h.gs_pos t ht).le) h.gs_le s(x, y)
  rwa [sum_Ico_eq_sub _ hs] at h1

theorem classes_Hi_change (K : Cst) (R : ℕ) (P : Course (Pr n)) {s0 T : ℕ} (hs : s0 ≤ T) (i : ℕ) (x y : Fin n) :
    |Hi K R P T i x y - Hi K R P s0 i x y| ≤ if s(x, y) ∈ classes_win P s0 T then 1 else 0 := by
  by_cases h1 : s(x, y) ∈ classes_win P s0 T
  · rw [ite_eq_left h1, abs_le]
    constructor <;> linarith [classes_Hi_nonneg K R P T i x y, classes_Hi_le K R P T i x y,
      classes_Hi_nonneg K R P s0 i x y, classes_Hi_le K R P s0 i x y]
  · rw [ite_eq_right h1]
    have h2 : (∃ s < T, s(x, y) ∈ insert (P s).m (P s).cl ∧ cl K R P s x ≤ i) ↔
        ∃ s < s0, s(x, y) ∈ insert (P s).m (P s).cl ∧ cl K R P s x ≤ i := by
      constructor
      · rintro ⟨s, hsT, h3, h4⟩
        refine ⟨s, ?_, h3, h4⟩
        by_contra h5
        exact h1 (mem_biUnion.2 ⟨s, mem_Ico.2 ⟨not_lt.1 h5, hsT⟩, h3⟩)
      · rintro ⟨s, hs0, h3⟩
        exact ⟨s, hs0.trans_le hs, h3⟩
    simp only [Hi, h2, sub_self, abs_zero, le_refl]

/-- The number of the pairs at `y` that are closed in the window. -/
theorem classes_om_le (P : Course (Pr n)) (s0 T : ℕ) (y : Fin n) :
    ((Ot P s0 y \ Ot P T y).card : ℝ) ≤ ∑ z, if s(y, z) ∈ classes_win P s0 T then (1 : ℝ) else 0 := by
  rw [sum_boole]
  norm_cast
  refine card_le_card fun z hz => ?_
  simp only [Ot, Nb, op, opn, closedAt, mem_sdiff, mem_filter, mem_univ, true_and, mem_biUnion, mem_range,
    not_and, not_exists] at hz ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  have h4 := h3 h1
  push Not at h4
  obtain ⟨s, hs, hs'⟩ := h4
  refine mem_biUnion.2 ⟨s, mem_Ico.2 ⟨?_, hs⟩, hs'⟩
  by_contra h5
  exact h2 s (not_le.1 h5) hs'

/-! ### The times `τ` -/

theorem classes_clk_mono (K : Cst) (P : Course (Pr n)) (x : Fin n) {s t : ℕ} (hst : s ≤ t) :
    clk K P s x ≤ clk K P t x := by
  have h1 : (Nt P s x).card ≤ (Nt P t x).card := by
    refine card_le_card fun y hy => ?_
    simp only [Nt, Nb, redAt, mem_filter, mem_univ, true_and, mem_image, mem_range] at hy ⊢
    obtain ⟨a, ha, h⟩ := hy
    exact ⟨a, ha.trans_le hst, h⟩
  have h2 : (Ot P t x).card ≤ (Ot P s x).card := by
    refine card_le_card fun y hy => ?_
    simp only [Ot, Nb, op, opn, closedAt, mem_filter, mem_univ, true_and, mem_sdiff, mem_biUnion, mem_range] at hy ⊢
    exact ⟨hy.1, fun ⟨a, ha, h⟩ => hy.2 ⟨a, ha.trans_le hst, h⟩⟩
  have h1' : ((Nt P s x).card : ℝ) ≤ (Nt P t x).card := by exact_mod_cast h1
  have h2' : ((Ot P t x).card : ℝ) ≤ (Ot P s x).card := by exact_mod_cast h2
  have h3 : (s : ℝ) ≤ t := by exact_mod_cast hst
  unfold clk
  gcongr

theorem classes_cl_mono (K : Cst) (R : ℕ) (P : Course (Pr n)) (x : Fin n) {s t : ℕ} (hst : s ≤ t) :
    cl K R P s x ≤ cl K R P t x :=
  max_le_max le_rfl (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left (classes_clk_mono K P x hst) (by positivity)))

theorem classes_tauN_le (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (i : ℕ) :
    tauN K R P T x i ≤ T :=
  Finset.sup_le fun _ ht => Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 ht).1)

theorem classes_le_tauN {K : Cst} {R : ℕ} {P : Course (Pr n)} {T t : ℕ} {x : Fin n} {i : ℕ} (ht : t ≤ T)
    (h : cl K R P t x ≤ i) : t ≤ tauN K R P T x i :=
  le_sup (f := id) (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ht), h⟩)

/-- At `tauN` itself the clock is in a cell `≤ i`, if `tauN` is not `0`. -/
theorem classes_cl_tauN {K : Cst} {R : ℕ} {P : Course (Pr n)} {T : ℕ} {x : Fin n} {i : ℕ}
    (h : tauN K R P T x i ≠ 0) : cl K R P (tauN K R P T x i) x ≤ i := by
  have hne : ((range (T + 1)).filter fun t => cl K R P t x ≤ i).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h1
    exact h (by rw [tauN, h1]; rfl)
  obtain ⟨t, ht, h1⟩ := exists_mem_eq_sup _ hne id
  have h2 : tauN K R P T x i = t := h1
  rw [h2]
  exact (mem_filter.1 ht).2

/-- `τ` at the time `s0` is the minimum of `τ` at the time `T` and `s0`. -/
theorem classes_tauN_min (K : Cst) (R : ℕ) (P : Course (Pr n)) {s0 T : ℕ} (hs : s0 ≤ T) (x : Fin n) (i : ℕ) :
    tauN K R P s0 x i = min (tauN K R P T x i) s0 := by
  refine le_antisymm (le_min ?_ (classes_tauN_le _ _ _ _ _ _)) ?_
  · by_cases h : tauN K R P s0 x i = 0
    · omega
    · exact classes_le_tauN ((classes_tauN_le _ _ _ _ _ _).trans hs) (classes_cl_tauN h)
  · by_cases h : tauN K R P T x i = 0
    · omega
    · refine classes_le_tauN (min_le_right _ _) ((classes_cl_mono K R P x (min_le_left _ _)).trans (classes_cl_tauN h))

theorem classes_tau_nonneg (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (i : ℕ) :
    0 ≤ tau K R P T x i := div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem classes_tau_le (h : Basic K P T) {s : ℕ} (hs : s ≤ T) (x : Fin n) (i : ℕ) : tau K R P s x i ≤ K.C₀ := by
  have hn : 0 < n := x.pos
  have h1 : (0 : ℝ) < n * K.q n := mul_pos (by exact_mod_cast hn) (by exact_mod_cast classes_q_pos K hn)
  rw [tau, div_le_iff₀ h1]
  have h2 : (tauN K R P s x i : ℝ) ≤ T := by exact_mod_cast (classes_tauN_le K R P s x i).trans hs
  linarith [h.turns]

end Kernels

end TriangleGame
