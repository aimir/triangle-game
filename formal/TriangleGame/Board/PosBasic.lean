module

public import TriangleGame.Board.Core

/-!
# Simple facts about positions

Open and closed pairs, Maker's neighbours, sums over the free claims. The facts in the first part hold for every
course; the others need that the turns before `T` are legal.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {P P' : Course (Pr n)} {s t t' T : ℕ} {x y z : Fin n} {e : Pr n}

/-! ### Facts for every course -/

theorem sets_mem_closedAt : e ∈ closedAt P t ↔ ∃ s < t, e ∈ insert (P s).m (P s).cl := by
  simp [closedAt]

theorem sets_closedAt_mono (h : t ≤ t') : closedAt P t ⊆ closedAt P t' := fun e he => by
  obtain ⟨s, hs, he⟩ := sets_mem_closedAt.1 he
  exact sets_mem_closedAt.2 ⟨s, hs.trans_le h, he⟩

theorem sets_closedAt_succ (P : Course (Pr n)) (t : ℕ) :
    closedAt P (t + 1) = insert (P t).m (P t).cl ∪ closedAt P t := by
  simp [closedAt, range_add_one]

theorem sets_mem_op : e ∈ op P t ↔ ¬ e.IsDiag ∧ e ∉ closedAt P t := by
  simp [op, opn]

theorem sets_op_sub (P : Course (Pr n)) (t : ℕ) : op P t ⊆ Erdos778.boardEdges n := sdiff_subset

theorem sets_op_anti (h : t ≤ t') : op P t' ⊆ op P t := sdiff_subset_sdiff subset_rfl (sets_closedAt_mono h)

theorem sets_op_succ (P : Course (Pr n)) (t : ℕ) : op P (t + 1) = op P t \ insert (P t).m (P t).cl := by
  ext e
  simp only [sets_mem_op, sets_closedAt_succ, mem_union, mem_sdiff]
  tauto

theorem sets_mem_board : e ∈ Erdos778.boardEdges n ↔ ¬ e.IsDiag := by
  simp

theorem sets_ne_of_board (h : s(x, y) ∈ Erdos778.boardEdges n) : x ≠ y := by
  simpa using sets_mem_board.1 h

theorem sets_ne_of_op (h : s(x, y) ∈ op P t) : x ≠ y := sets_ne_of_board (sets_op_sub P t h)

theorem sets_mem_redAt : e ∈ redAt P t ↔ ∃ s < t, (P s).m = e := by simp [redAt]

theorem sets_redAt_mono (h : t ≤ t') : redAt P t ⊆ redAt P t' := fun e he => by
  obtain ⟨s, hs, he⟩ := sets_mem_redAt.1 he
  exact sets_mem_redAt.2 ⟨s, hs.trans_le h, he⟩

theorem sets_redAt_sub_closedAt (P : Course (Pr n)) (t : ℕ) : redAt P t ⊆ closedAt P t :=
  closedAt_eq P t ▸ subset_union_left

theorem sets_disjoint_redAt_op (h : t ≤ t') : Disjoint (redAt P t) (op P t') :=
  disjoint_left.2 fun _ he ho =>
    (sets_mem_op.1 ho).2 (sets_closedAt_mono h (sets_redAt_sub_closedAt P t he))

theorem sets_mem_Nb {A : Finset (Pr n)} : y ∈ Nb A x ↔ s(x, y) ∈ A := by simp [Nb]

theorem sets_Nb_mono {A A' : Finset (Pr n)} (h : A ⊆ A') (x : Fin n) : Nb A x ⊆ Nb A' x := fun _ hy =>
  sets_mem_Nb.2 (h (sets_mem_Nb.1 hy))

theorem sets_mem_Nb_comm {A : Finset (Pr n)} : y ∈ Nb A x ↔ x ∈ Nb A y := by
  rw [sets_mem_Nb, sets_mem_Nb, Sym2.eq_swap]

theorem sets_mem_Nt : y ∈ Nt P t x ↔ s(x, y) ∈ redAt P t := sets_mem_Nb

theorem sets_mem_Ot : y ∈ Ot P t x ↔ s(x, y) ∈ op P t := sets_mem_Nb

theorem sets_mem_Nt_comm : y ∈ Nt P t x ↔ x ∈ Nt P t y := sets_mem_Nb_comm

theorem sets_mem_Ot_comm : y ∈ Ot P t x ↔ x ∈ Ot P t y := sets_mem_Nb_comm

theorem sets_Nt_mono (h : t ≤ t') (x : Fin n) : Nt P t x ⊆ Nt P t' x := sets_Nb_mono (sets_redAt_mono h) x

theorem sets_Ot_anti (h : t ≤ t') (x : Fin n) : Ot P t' x ⊆ Ot P t x := sets_Nb_mono (sets_op_anti h) x

theorem sets_disjoint_Nt_Ot (h : t ≤ t') (x : Fin n) : Disjoint (Nt P t x) (Ot P t' x) :=
  disjoint_left.2 fun _ h1 h2 => disjoint_left.1 (sets_disjoint_redAt_op h) (sets_mem_Nt.1 h1) (sets_mem_Ot.1 h2)

theorem sets_not_mem_Ot (P : Course (Pr n)) (t : ℕ) (x : Fin n) : x ∉ Ot P t x := fun h =>
  sets_ne_of_op (sets_mem_Ot.1 h) rfl

theorem sets_card_Nb_le {A : Finset (Pr n)} (hA : A ⊆ Erdos778.boardEdges n) (x : Fin n) :
    (Nb A x).card + 1 ≤ n := by
  have h : x ∉ Nb A x := fun h => sets_ne_of_board (hA (sets_mem_Nb.1 h)) rfl
  have := card_le_univ (insert x (Nb A x))
  rwa [card_insert_of_notMem h, Fintype.card_fin] at this

theorem sets_card_Ot_le (P : Course (Pr n)) (t : ℕ) (x : Fin n) : (Ot P t x).card + 1 ≤ n :=
  sets_card_Nb_le (sets_op_sub P t) x

theorem sets_Nt_succ (P : Course (Pr n)) (t : ℕ) (x : Fin n) :
    Nt P (t + 1) x = Nt P t x ∪ Nb {(P t).m} x := by
  ext y
  simp only [mem_union, sets_mem_Nt, sets_mem_Nb, redAt_succ, mem_insert, mem_singleton]
  tauto

theorem sets_card_Nb_singleton (e : Pr n) (x : Fin n) : (Nb {e} x).card = if x ∈ e then 1 else 0 := by
  split_ifs with h
  · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 h
    rw [card_eq_one]
    refine ⟨y, ?_⟩
    ext z
    simp only [sets_mem_Nb, mem_singleton, Sym2.eq_iff]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact h.2.trans h.1
    · rintro rfl
      simp
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy
    rw [sets_mem_Nb, mem_singleton] at hy
    exact h (hy ▸ Sym2.mem_mk_left x y)

/-- One play adds at most one Maker neighbour. -/
theorem sets_card_Nt_succ_le (P : Course (Pr n)) (t : ℕ) (x : Fin n) :
    (Nt P (t + 1) x).card ≤ (Nt P t x).card + if x ∈ (P t).m then 1 else 0 := by
  rw [sets_Nt_succ, ← sets_card_Nb_singleton]
  exact card_union_le _ _

theorem sets_Sc_comm (red O : Finset (Pr n)) (x y : Fin n) : Sc red O x y = Sc red O y x := by
  unfold Sc
  rw [add_comm]

theorem sets_St_comm (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : St K P t x y = St K P t y x := by
  unfold St
  rw [sets_Sc_comm]

theorem sets_Zg_comm (K : Cst) (red O : Finset (Pr n)) (x y : Fin n) : Zg K red O x y = Zg K red O y x := by
  unfold Zg
  rw [sets_Sc_comm, max_comm]

theorem sets_St_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ St K P t x y := by
  unfold St
  positivity

theorem sets_lam_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : 0 ≤ lam K P t x := by
  unfold lam
  positivity

theorem sets_gs_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) : 0 ≤ gs K P t := by
  unfold gs gw
  positivity

theorem sets_Dt_comm (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : Dt K P t x y = Dt K P t y x := by
  unfold Dt
  rw [Sym2.eq_swap]

theorem sets_Dt_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ Dt K P t x y :=
  sum_nonneg fun s _ => by split_ifs <;> simp [sets_gs_nonneg]

theorem sets_Dt_mono (K : Cst) (P : Course (Pr n)) (h : t ≤ t') (x y : Fin n) : Dt K P t x y ≤ Dt K P t' x y :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun s _ _ => by split_ifs <;> simp [sets_gs_nonneg]

/-! ### Adaptedness: everything depends only on the turns before `t` -/

section Congr

variable (h : ∀ s < t, P s = P' s)
include h

theorem sets_op_congr : op P t = op P' t := opn_congr h

theorem sets_Nt_congr (x : Fin n) : Nt P t x = Nt P' t x := by rw [Nt, Nt, redAt_congr h]

theorem sets_Ot_congr (x : Fin n) : Ot P t x = Ot P' t x := by rw [Ot, Ot, sets_op_congr h]

theorem sets_St_congr (K : Cst) (x y : Fin n) : St K P t x y = St K P' t x y := by
  rw [St, St, redAt_congr h, sets_op_congr h]

theorem sets_Zt_congr (K : Cst) (x y : Fin n) : Zt K P t x y = Zt K P' t x y := by
  rw [Zt, Zt, redAt_congr h, sets_op_congr h]

theorem sets_lam_congr (K : Cst) (x : Fin n) : lam K P t x = lam K P' t x := by rw [lam, lam, sets_Nt_congr h]

theorem sets_clk_congr (K : Cst) (x : Fin n) : clk K P t x = clk K P' t x := by
  rw [clk, clk, sets_Nt_congr h, sets_Ot_congr h]

theorem sets_cl_congr (K : Cst) (R : ℕ) (x : Fin n) : cl K R P t x = cl K R P' t x := by
  rw [cl, cl, sets_clk_congr h]

theorem sets_Dt_congr (K : Cst) (x y : Fin n) : Dt K P t x y = Dt K P' t x y :=
  sum_congr rfl fun s hs => by rw [gs, gs, gw, gw, h s (mem_range.1 hs)]

theorem sets_load_congr (K : Cst) (x : Fin n) : load K P t x = load K P' t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have h1 : load K P t = load K P' t := funext fun x => ih (fun s hs => h s (hs.trans t.lt_succ_self)) x
    have h2 := h t t.lt_succ_self
    simp only [load, h1, h2]

theorem sets_Ou_congr (K : Cst) (x : Fin n) : Ou K P t x = Ou K P' t x := by
  rw [Ou, Ou, sets_Ot_congr h, sets_load_congr h]

end Congr

/-! ### Sums over the pairs at a vertex -/

/-- A sum over the pairs of `A` at `x`, as a sum over the other ends. -/
theorem sets_sum_mem {M : Type*} [AddCommMonoid M] (A : Finset (Pr n)) (x : Fin n) (g : Pr n → M) :
    ∑ e ∈ A, (if x ∈ e then g e else 0) = ∑ y ∈ Nb A x, g s(x, y) := by
  rw [← sum_filter]
  symm
  refine sum_nbij (fun y => s(x, y)) ?_ ?_ ?_ fun _ _ => rfl
  · intro y hy
    exact mem_filter.2 ⟨sets_mem_Nb.1 hy, Sym2.mem_mk_left x y⟩
  · intro y _ y' _ h
    exact Sym2.congr_right.1 h
  · intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 h2
    exact ⟨y, mem_coe.2 (sets_mem_Nb.2 h1), rfl⟩

theorem sets_card_Nb_eq (A : Finset (Pr n)) (x : Fin n) :
    ((Nb A x).card : ℝ) = ∑ e ∈ A, if x ∈ e then (1 : ℝ) else 0 := by
  rw [sets_sum_mem A x fun _ => (1 : ℝ)]
  simp

/-- A sum over the ordered pairs `(x, y)` with `xy ∈ A`: every pair of `A` occurs in both orders. -/
theorem sets_sum_ordered {A : Finset (Pr n)} (hA : A ⊆ Erdos778.boardEdges n) (g : Fin n → Fin n → ℝ)
    (G : Pr n → ℝ) (hG : ∀ x y, G s(x, y) = g x y + g y x) :
    ∑ x, ∑ y, (if s(x, y) ∈ A then g x y else 0) = ∑ e ∈ A, G e := by
  have key : ∀ e ∈ A, ∑ x, ∑ y, (if s(x, y) = e then g x y else 0) = G e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
    have hab : a ≠ b := sets_ne_of_board (hA he)
    rw [hG]
    have : ∀ x y, (if s(x, y) = s(a, b) then g x y else 0) =
        (if x = a then (if y = b then g x y else 0) else 0) + (if x = b then (if y = a then g x y else 0) else 0) := by
      intro x y
      by_cases h1 : x = a
      · subst h1
        by_cases h2 : y = b
        · subst h2
          simp [hab]
        · simp [h2, hab]
      · by_cases h2 : x = b
        · subst h2
          simp [h1]
        · simp [h1, h2]
    simp_rw [this, sum_add_distrib]
    simp [sum_ite_eq']
  rw [← sum_congr rfl key, sum_comm (s := A)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun y _ => ?_
  simp

/-! ### Legal turns -/

section Legal

variable (hL : Legal (Erdos778.boardEdges n) P T)
include hL

theorem sets_legal_mono (h : t ≤ T) : Legal (Erdos778.boardEdges n) P t where
  maker_mem s hs := hL.maker_mem s (hs.trans_le h)
  free_sub s hs := hL.free_sub s (hs.trans_le h)
  cl_sub s hs := hL.cl_sub s (hs.trans_le h)

/-- All pairs that are closed in turn `t` were open before. -/
theorem sets_new_sub (h : t < T) : insert (P t).m (P t).cl ⊆ op P t := by
  intro e he
  rcases mem_insert.1 he with rfl | he
  · exact hL.maker_mem t h
  · exact mem_of_mem_erase (hL.cl_sub t h he)

theorem sets_maker_not_mem_cl (h : t < T) : (P t).m ∉ (P t).cl := fun he =>
  notMem_erase _ _ (hL.cl_sub t h he)

/-- No pair is closed twice. -/
theorem sets_closed_once (h : t < T) (hs : s < t) (he : e ∈ insert (P s).m (P s).cl) :
    e ∉ insert (P t).m (P t).cl := fun he' =>
  (sets_mem_op.1 (sets_new_sub hL h he')).2 (sets_mem_closedAt.2 ⟨s, hs, he⟩)

theorem sets_closed_unique (h : t < T) (hs : s < T) (he : e ∈ insert (P s).m (P s).cl)
    (he' : e ∈ insert (P t).m (P t).cl) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd he' (sets_closed_once hL h h1 he)
  · exact h1
  · exact absurd he (sets_closed_once hL hs h1 he')

theorem sets_maker_unique (h : t < T) (hs : s < T) (he : (P s).m = (P t).m) : s = t :=
  sets_closed_unique hL h hs (mem_insert_self _ _) (he ▸ mem_insert_self _ _)

theorem sets_free_sub_op (h : t < T) : (P t).free ⊆ op P t := fun _ he =>
  sets_new_sub hL h (mem_insert_of_mem (hL.free_sub t h he))

theorem sets_free_unique (h : t < T) (hs : s < T) (he : e ∈ (P s).free) (he' : e ∈ (P t).free) : s = t :=
  sets_closed_unique hL h hs (mem_insert_of_mem (hL.free_sub s hs he)) (mem_insert_of_mem (hL.free_sub t h he'))

theorem sets_closedAt_sub (h : t ≤ T) : closedAt P t ⊆ Erdos778.boardEdges n := fun e he => by
  obtain ⟨s, hs, he⟩ := sets_mem_closedAt.1 he
  exact sets_op_sub P s (sets_new_sub hL (hs.trans_le h) he)

theorem sets_redAt_sub (h : t ≤ T) : redAt P t ⊆ Erdos778.boardEdges n :=
  (sets_redAt_sub_closedAt P t).trans (sets_closedAt_sub hL h)

theorem sets_ne_of_red (h : t ≤ T) (he : s(x, y) ∈ redAt P t) : x ≠ y := sets_ne_of_board (sets_redAt_sub hL h he)

theorem sets_not_mem_Nt (h : t ≤ T) (x : Fin n) : x ∉ Nt P t x := fun hx =>
  sets_ne_of_red hL h (sets_mem_Nt.1 hx) rfl

theorem sets_card_Nt_le (h : t ≤ T) (x : Fin n) : (Nt P t x).card + 1 ≤ n :=
  sets_card_Nb_le (sets_redAt_sub hL h) x

/-- A sum over Maker's plays in the turns before `t`. -/
theorem sets_sum_red {M : Type*} [AddCommMonoid M] (h : t ≤ T) (g : Pr n → M) :
    ∑ e ∈ redAt P t, g e = ∑ s ∈ range t, g (P s).m :=
  sum_image fun _ hs _ hs' he =>
    sets_maker_unique hL ((mem_range.1 hs').trans_le h) ((mem_range.1 hs).trans_le h) he

/-- The number of Maker neighbours is the number of plays at `x`. -/
theorem sets_card_Nt_eq (h : t ≤ T) (x : Fin n) :
    ((Nt P t x).card : ℝ) = ∑ s ∈ range t, if x ∈ (P s).m then (1 : ℝ) else 0 := by
  rw [Nt, sets_card_Nb_eq, sets_sum_red hL h fun e => if x ∈ e then (1 : ℝ) else 0]

theorem sets_card_redAt (h : t ≤ T) : (redAt P t).card = t := by
  rw [card_eq_sum_ones, sets_sum_red hL h]
  simp

/-- The free claims of the turns before `t`. -/
theorem sets_sum_free {M : Type*} [AddCommMonoid M] (h : t ≤ T) (g : Pr n → M) :
    ∑ e ∈ (range t).biUnion fun s => (P s).free, g e = ∑ s ∈ range t, ∑ e ∈ (P s).free, g e := by
  refine sum_biUnion fun s hs s' hs' hne => disjoint_left.2 fun e he he' => hne ?_
  exact sets_free_unique hL ((mem_range.1 hs').trans_le h) ((mem_range.1 hs).trans_le h) he he'

theorem sets_frees_sub (h : t ≤ T) : ((range t).biUnion fun s => (P s).free) ⊆ Erdos778.boardEdges n := by
  intro e he
  obtain ⟨s, hs, he⟩ := mem_biUnion.1 he
  exact sets_op_sub P s (sets_free_sub_op hL ((mem_range.1 hs).trans_le h) he)

/-- There are at most `n²/2` free claims. -/
theorem sets_sum_card_free (h : t ≤ T) : ∑ s ∈ range t, ((P s).free.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h1 := sets_sum_free hL h fun _ => (1 : ℝ)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  rw [← h1]
  have h2 : (((range t).biUnion fun s => (P s).free).card : ℝ) ≤ (Erdos778.boardEdges n).card := by
    exact_mod_cast card_le_card (sets_frees_sub hL h)
  refine h2.trans ?_
  have h3 : (Erdos778.boardEdges n).card = n.choose 2 := by
    rw [Erdos778.boardEdges, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have h4 : n.choose 2 * 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h5 : ((n.choose 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast h4
  rw [h3]
  linarith

/-- There are at most `n` free claims at `x`. -/
theorem sets_sum_free_at (h : t ≤ T) (x : Fin n) :
    ∑ s ∈ range t, ∑ e ∈ (P s).free, (if x ∈ e then (1 : ℝ) else 0) ≤ n := by
  rw [← sets_sum_free hL h fun e => if x ∈ e then (1 : ℝ) else 0, ← sets_card_Nb_eq]
  exact_mod_cast (Nat.le_succ _).trans (sets_card_Nb_le (sets_frees_sub hL h) x)

/-- `D̃` is `g_s` for a free claim of turn `s < t`. -/
theorem sets_Dt_eq (K : Cst) (h : t ≤ T) (hs : s < t) (he : s(x, y) ∈ (P s).free) : Dt K P t x y = gs K P s := by
  unfold Dt
  rw [sum_eq_single s, ite_eq_left he]
  · intro s' hs' hne
    rw [ite_eq_right fun he' => hne (sets_free_unique hL (hs.trans_le h) ((mem_range.1 hs').trans_le h) he' he)]
  · exact fun h => absurd (mem_range.2 hs) h

theorem sets_Dt_le (K : Cst) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ s < t, gs K P s ≤ C) (h : t ≤ T) (x y : Fin n) :
    Dt K P t x y ≤ C := by
  by_cases hs : ∃ s < t, s(x, y) ∈ (P s).free
  · obtain ⟨s, hs, he⟩ := hs
    rw [sets_Dt_eq hL K h hs he]
    exact hg s hs
  · rw [Dt, sum_eq_zero]
    · exact hC
    · intro s hs'
      rw [ite_eq_right fun he => hs ⟨s, mem_range.1 hs', he⟩]

end Legal

theorem sets_Dt_eq_zero (K : Cst) (h : ∀ s < t, s(x, y) ∉ (P s).free) : Dt K P t x y = 0 :=
  sum_eq_zero fun s hs => ite_eq_right (h s (mem_range.1 hs))

/-- The sum of a row of `D̃`, as a sum over the turns. -/
theorem sets_sum_Dt (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) :
    ∑ y, Dt K P t x y = ∑ s ∈ range t, gs K P s * ∑ e ∈ (P s).free, if x ∈ e then (1 : ℝ) else 0 := by
  unfold Dt
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sets_sum_mem (P s).free x fun _ => (1 : ℝ), sum_const, nsmul_eq_mul, mul_one, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_comm]
  rfl

/-! ### Consequences of the rules -/

theorem sets_six_sub (K : Cst) (P : Course (Pr n)) (t : ℕ) : six K P t ⊆ op P t \ insert (P t).m (P t).pre := by
  intro e he
  simp only [six, sixClaims, mem_biUnion, mem_image, mem_filter] at he
  obtain ⟨x, -, k, ⟨hk, -⟩, rfl⟩ := he
  exact sets_mem_Nb.1 hk

theorem sets_core_legal {K : Cst} (h : Core K P T) : Legal (Erdos778.boardEdges n) P T where
  maker_mem t ht := (h.turn t ht).maker_mem
  free_sub t ht e he := by
    rw [(h.turn t ht).cl_eq]
    exact mem_union_left _ (mem_sdiff.1 ((h.turn t ht).free_sub he)).1
  cl_sub t ht e he := by
    rw [(h.turn t ht).cl_eq] at he
    rcases mem_union.1 he with he | he
    · exact (h.turn t ht).pre_sub he
    · have := sets_six_sub K P t he
      simp only [mem_sdiff, mem_insert, not_or] at this
      exact mem_erase.2 ⟨this.2.1, this.1⟩

theorem sets_core_mono {K : Cst} (h : Core K P T) (ht : t ≤ T) : Core K P t where
  ne := h.ne.mono (sets_op_anti ht)
  small s hs := h.small s (hs.trans_le ht)
  turn s hs := h.turn s (hs.trans_le ht)

theorem sets_core_ne {K : Cst} (h : Core K P T) (ht : t ≤ T) : (op P t).Nonempty := h.ne.mono (sets_op_anti ht)

theorem sets_core_pos {K : Cst} (h : Core K P T) : 1 < n := by
  obtain ⟨e, he⟩ := h.ne
  induction e using Sym2.ind with
  | _ a b =>
  have := sets_ne_of_op he
  by_contra hn
  exact this (Fin.ext (by omega))

/-- The number of the threats is `q S`. -/
theorem sets_card_threats {red O : Finset (Pr n)} (hr : red ⊆ Erdos778.boardEdges n) (hxy : x ≠ y) :
    (threats red O s(x, y)).card = Sc red O x y := by
  have h : threats red O s(x, y) =
      ((Nb red x ∩ Nb O y).image fun z => s(y, z)) ∪ (Nb red y ∩ Nb O x).image fun z => s(x, z) := by
    ext e
    simp only [threats, mem_filter, mem_union, mem_image, mem_inter, sets_mem_Nb]
    constructor
    · rintro ⟨he, a, b, z, h1, rfl, h2⟩
      rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨z, ⟨h2, he⟩, rfl⟩
      · exact Or.inl ⟨z, ⟨h2, he⟩, rfl⟩
    · rintro (⟨z, ⟨h1, h2⟩, rfl⟩ | ⟨z, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨h2, y, x, z, Sym2.eq_swap, rfl, h1⟩
      · exact ⟨h2, x, y, z, rfl, rfl, h1⟩
  rw [h, card_union_of_disjoint, card_image_of_injective _ fun _ _ => Sym2.congr_right.1,
    card_image_of_injective _ fun _ _ => Sym2.congr_right.1, Sc]
  rw [disjoint_left]
  intro e he he'
  simp only [mem_image, mem_inter, sets_mem_Nb] at he he'
  obtain ⟨z, ⟨h1, -⟩, rfl⟩ := he
  obtain ⟨z', ⟨h2, -⟩, h3⟩ := he'
  rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨rfl, -⟩
  · exact hxy h4
  · exact sets_ne_of_board (hr h1) rfl

theorem sets_card_thr (hL : Legal (Erdos778.boardEdges n) P T) (h : t < T) (hm : (P t).m = s(x, y)) :
    (thr P t).card = Sc (redAt P t) (op P t) x y := by
  rw [thr, hm]
  refine sets_card_threats (sets_redAt_sub hL h.le) (sets_ne_of_op (P := P) (t := t) ?_)
  exact hm ▸ hL.maker_mem t h

end TriangleGame
