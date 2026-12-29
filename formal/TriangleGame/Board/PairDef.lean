module

public import TriangleGame.Board.Core

/-!
# Preparations for Proposition 2 (`p:pair`) of `part2/finite.tex`

The weights of the free claims `D̃`, the exponents `Q` and the weights `W`: bounds, symmetry, monotonicity.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T : ℕ}

/-! ### Constants -/

theorem pair_C₀_pos (K : Cst) : 0 < K.C₀ := by
  have := K.η_pos
  have := K.β_gt
  unfold Cst.C₀
  positivity

theorem pair_Λ_pos (K : Cst) : 0 < K.Λ := by
  have := pair_C₀_pos K
  unfold Cst.Λ
  positivity

theorem pair_βn_nonneg (K : Cst) (n : ℕ) : 0 ≤ K.βn n := by
  unfold Cst.βn
  positivity

/-! ### Open pairs -/

theorem pair_op_anti (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) : op P t ⊆ op P s :=
  Calibration.opn_anti _ P h

theorem pair_ne_of_op {t : ℕ} {x y : Fin n} (h : s(x, y) ∈ op P t) : x ≠ y := by
  have h1 := (mem_sdiff.1 h).1
  simpa [Erdos778.boardEdges] using h1

theorem pair_closed {s t : ℕ} (hs : s < t) {e : Pr n} (he : e ∈ insert (P s).m (P s).cl) : e ∉ op P t := by
  intro h
  refine (mem_sdiff.1 h).2 ?_
  exact mem_biUnion.2 ⟨s, mem_range.2 hs, he⟩

theorem pair_free_op (hB : Basic0 K P T) {s : ℕ} (hs : s < T) {e : Pr n} (he : e ∈ (P s).free) : e ∈ op P s :=
  mem_of_mem_erase (hB.legal.cl_sub s hs (hB.legal.free_sub s hs he))

theorem pair_free_closed (hB : Basic0 K P T) {s t : ℕ} (hs : s < T) (hst : s < t) {e : Pr n}
    (he : e ∈ (P s).free) : e ∉ op P t :=
  pair_closed hst (mem_insert_of_mem (hB.legal.free_sub s hs he))

theorem pair_free_unique (hB : Basic0 K P T) {s t : ℕ} (hs : s < T) (ht : t < T) {e : Pr n}
    (h1 : e ∈ (P s).free) (h2 : e ∈ (P t).free) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact absurd (pair_free_op hB ht h2) (pair_free_closed hB hs h h1)
  · exact h
  · exact absurd (pair_free_op hB hs h1) (pair_free_closed hB ht h h2)

/-! ### The weights of the free claims -/

/-- The weight that the pair `xy` gets in turn `t`. -/
noncomputable def pairD (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : ℝ :=
  if s(x, y) ∈ (P t).free then gs K P t else 0

theorem pair_gs_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) : 0 ≤ gs K P t := by
  unfold gs gw
  positivity

theorem pairD_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ pairD K P t x y := by
  unfold pairD
  split_ifs
  · exact pair_gs_nonneg K P t
  · exact le_rfl

theorem pairD_symm (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : pairD K P t x y = pairD K P t y x := by
  unfold pairD
  rw [Sym2.eq_swap]

theorem pair_Dt_succ (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) :
    Dt K P (t + 1) x y = Dt K P t x y + pairD K P t x y := sum_range_succ _ _

theorem pair_Dt_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ Dt K P t x y :=
  sum_nonneg fun s _ => pairD_nonneg K P s x y

theorem pair_Dt_symm (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : Dt K P t x y = Dt K P t y x :=
  sum_congr rfl fun s _ => pairD_symm K P s x y

/-- A pair is claimed at most once: sums over the free claims of the pair `xy` have at most one term. -/
theorem pair_sum_free (hB : Basic0 K P T) (x y : Fin n) : ∃ t₀ ≤ T, ∀ ψ : ℕ → ℝ, (∀ t, 0 ≤ ψ t) →
    ∑ s ∈ range T, pairD K P s x y * ψ s ≤ K.C₀ * ψ t₀ := by
  have hC := (pair_C₀_pos K).le
  by_cases h : ∃ s < T, s(x, y) ∈ (P s).free
  · obtain ⟨s, hs, h1⟩ := h
    refine ⟨s, hs.le, fun ψ hψ => ?_⟩
    rw [sum_eq_single_of_mem s (mem_range.2 hs)]
    · refine mul_le_mul_of_nonneg_right ?_ (hψ s)
      rw [pairD, ite_eq_left h1]
      exact hB.gs_le s hs
    · intro t ht hts
      rw [pairD, ite_eq_right, zero_mul]
      exact fun h2 => hts (pair_free_unique hB (mem_range.1 ht) hs h2 h1)
  · refine ⟨0, Nat.zero_le _, fun ψ hψ => ?_⟩
    rw [sum_eq_zero]
    · exact mul_nonneg hC (hψ 0)
    · intro t ht
      rw [pairD, ite_eq_right, zero_mul]
      exact fun h2 => h ⟨t, mem_range.1 ht, h2⟩

theorem pair_Dt_le (hB : Basic0 K P T) {t : ℕ} (ht : t ≤ T) (x y : Fin n) : Dt K P t x y ≤ K.C₀ := by
  obtain ⟨t₀, -, h⟩ := pair_sum_free hB x y
  have h1 := h (fun _ => 1) fun _ => zero_le_one
  simp only [mul_one] at h1
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ht) fun s _ _ => pairD_nonneg K P s x y) h1

theorem pairD_le (hB : Basic0 K P T) {t : ℕ} (ht : t < T) (x y : Fin n) :
    pairD K P t x y ≤ if s(x, y) ∈ (P t).free then K.C₀ else 0 := by
  unfold pairD
  split_ifs
  · exact hB.gs_le t ht
  · exact le_rfl

/-! ### The exponents and the weights -/

theorem pair_Qt_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ Qt K P t x y :=
  div_nonneg (sum_nonneg fun z _ => mul_nonneg (pair_Dt_nonneg K P t x z) (pair_Dt_nonneg K P t y z))
    (Nat.cast_nonneg n)

theorem pair_Qt_symm (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : Qt K P t x y = Qt K P t y x := by
  unfold Qt
  simp only [mul_comm]

theorem pair_Qt_le (hB : Basic0 K P T) {t : ℕ} (ht : t ≤ T) (x y : Fin n) : Qt K P t x y ≤ K.C₀ ^ 2 := by
  have hn : 0 < n := x.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Qt
  rw [div_le_iff₀ hn']
  have hC := (pair_C₀_pos K).le
  calc ∑ z, Dt K P t x z * Dt K P t y z ≤ ∑ _z : Fin n, K.C₀ * K.C₀ :=
        sum_le_sum fun z _ => mul_le_mul (pair_Dt_le hB ht x z) (pair_Dt_le hB ht y z)
          (pair_Dt_nonneg K P t y z) hC
    _ = K.C₀ ^ 2 * n := by simp; ring

/-- The growth of `Q` in one turn. -/
theorem pair_Qt_succ (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) :
    Qt K P (t + 1) x y - Qt K P t x y = (∑ z, (pairD K P t x z * Dt K P t y z + Dt K P t x z * pairD K P t y z +
      pairD K P t x z * pairD K P t y z)) / n := by
  unfold Qt
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [pair_Dt_succ, pair_Dt_succ]
  ring

theorem pair_Qt_mono (K : Cst) (P : Course (Pr n)) (x y : Fin n) : Monotone fun t => Qt K P t x y := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [← sub_nonneg, pair_Qt_succ]
  refine div_nonneg (sum_nonneg fun z _ => ?_) (Nat.cast_nonneg n)
  have h1 := pairD_nonneg K P t x z
  have h2 := pairD_nonneg K P t y z
  have h3 := pair_Dt_nonneg K P t x z
  have h4 := pair_Dt_nonneg K P t y z
  positivity

theorem pair_Wt_symm (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : Wt K P t x y = Wt K P t y x := by
  unfold Wt
  rw [pair_Qt_symm]

theorem pair_Wt_pos (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 < Wt K P t x y := Real.exp_pos _

theorem pair_Wt_mono (K : Cst) (P : Course (Pr n)) (x y : Fin n) : Monotone fun t => Wt K P t x y :=
  fun _ _ h => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pair_Qt_mono K P x y h) (pair_βn_nonneg K n))

theorem pair_Wt_zero (K : Cst) (P : Course (Pr n)) (x y : Fin n) : Wt K P 0 x y = 1 := by
  simp [Wt, Qt, Dt]

theorem pair_Wt_le (hB : Basic0 K P T) (hβ : K.βn n ≤ 2 * K.β) {t : ℕ} (ht : t ≤ T) (x y : Fin n) :
    Wt K P t x y ≤ Real.exp K.B := by
  have h0 := K.β_gt
  refine Real.exp_le_exp.2 ?_
  unfold Cst.B
  exact mul_le_mul hβ (pair_Qt_le hB ht x y) (pair_Qt_nonneg K P t x y) (by linarith)

/-! ### Claims at a vertex -/

/-- The number of free claims at `x` in turn `t`. -/
noncomputable def pairFree (P : Course (Pr n)) (t : ℕ) (x : Fin n) : ℕ :=
  (univ.filter fun z => s(x, z) ∈ (P t).free).card

theorem pairFree_le (P : Course (Pr n)) (t : ℕ) (x : Fin n) : pairFree P t x ≤ (P t).free.card := by
  refine card_le_card_of_injOn (fun z => s(x, z)) (fun z hz => (mem_filter.1 hz).2) ?_
  intro a _ b _ h
  exact Sym2.congr_right.1 h

theorem pair_free_card (hB : Basic0 K P T) {t : ℕ} (ht : t < T) : (P t).free.card ≤ K.q n :=
  le_trans (Nat.le_add_right _ _) (hB.turn t ht).free_card_le

theorem pairFree_sum (P : Course (Pr n)) (t : ℕ) : ∑ x, pairFree P t x ≤ 2 * (P t).free.card := by
  have h : ∑ x, pairFree P t x = (univ.filter fun p : Fin n × Fin n => s(p.1, p.2) ∈ (P t).free).card := by
    rw [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => by rw [pairFree, card_filter]
  rw [h]
  refine card_le_mul_card_image_of_maps_to (f := fun p : Fin n × Fin n => s(p.1, p.2))
    (fun p hp => (mem_filter.1 hp).2) 2 fun e _ => ?_
  induction e with
  | _ a b =>
    refine le_trans (card_le_card (t := {(a, b), (b, a)}) ?_) card_le_two
    intro p hp
    have := (mem_filter.1 hp).2
    rw [Sym2.eq_iff] at this
    rcases p with ⟨c, d⟩
    simpa using this

theorem pairFree_sum_sq (hB : Basic0 K P T) {t : ℕ} (ht : t < T) :
    ∑ x, (pairFree P t x : ℝ) ^ 2 ≤ 2 * (K.q n : ℝ) ^ 2 := by
  have h1 := pair_free_card hB ht
  have h2 : ∑ x, (pairFree P t x : ℝ) ≤ 2 * K.q n := by
    exact_mod_cast (pairFree_sum P t).trans (Nat.mul_le_mul_left 2 h1)
  calc ∑ x, (pairFree P t x : ℝ) ^ 2 ≤ ∑ x, (K.q n : ℝ) * pairFree P t x := by
        refine sum_le_sum fun x _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (pairFree_le P t x).trans h1) (Nat.cast_nonneg _)
    _ = K.q n * ∑ x, (pairFree P t x : ℝ) := by rw [mul_sum]
    _ ≤ K.q n * (2 * K.q n) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = _ := by ring

theorem pairD_sum_le (hB : Basic0 K P T) {t : ℕ} (ht : t < T) (x : Fin n) :
    ∑ z, pairD K P t x z ≤ K.C₀ * pairFree P t x := by
  calc ∑ z, pairD K P t x z ≤ ∑ z, if s(x, z) ∈ (P t).free then K.C₀ else 0 := sum_le_sum fun z _ => pairD_le hB ht x z
    _ = K.C₀ * pairFree P t x := by rw [← sum_filter, sum_const, nsmul_eq_mul, pairFree, mul_comm]

/-- `Q(x,y)` grows by at most `C₀² (u(x) + u(y)) / n` in one turn. -/
theorem pair_Qt_step (hB : Basic0 K P T) {t : ℕ} (ht : t < T) (x y : Fin n) :
    Qt K P (t + 1) x y - Qt K P t x y ≤ K.C₀ ^ 2 * (pairFree P t x + pairFree P t y) / n := by
  have hC := (pair_C₀_pos K).le
  rw [pair_Qt_succ]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  calc _ ≤ ∑ z, (pairD K P t x z * K.C₀ + K.C₀ * pairD K P t y z) := by
        refine sum_le_sum fun z _ => ?_
        have h1 := pair_Dt_le hB ht y z
        rw [Nat.succ_eq_add_one, pair_Dt_succ] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (pairD_nonneg K P t x z)
        have h3 := mul_le_mul_of_nonneg_right (pair_Dt_le hB ht.le x z) (pairD_nonneg K P t y z)
        linarith
    _ = K.C₀ * ∑ z, pairD K P t x z + K.C₀ * ∑ z, pairD K P t y z := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum]; ring
    _ ≤ K.C₀ * (K.C₀ * pairFree P t x) + K.C₀ * (K.C₀ * pairFree P t y) :=
        add_le_add (mul_le_mul_of_nonneg_left (pairD_sum_le hB ht x) hC)
          (mul_le_mul_of_nonneg_left (pairD_sum_le hB ht y) hC)
    _ = _ := by ring

end TriangleGame
