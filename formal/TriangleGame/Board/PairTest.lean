module

public import TriangleGame.Board.PairTurn

/-!
# Proposition 2 (`p:pair`) of `part2/finite.tex`: the test and its movement
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T : ℕ} {X Y : Finset (Fin n)} {tx : Fin n → ℕ}

/-- `a(x,k) + a(k,x) + b(x,k) + b(k,x)` for the pair `e = xk`. -/
noncomputable def pairG (K : Cst) (X Y : Finset (Fin n)) (tx : Fin n → ℕ) (P : Course (Pr n)) (t : ℕ) (e : Pr n) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n => s(p.1, p.2) = e), pairA K X Y tx P t p.1 p.2

/-- The bound `4 Λ q e^B` for `pairG`. -/
noncomputable def pairN (K : Cst) (n : ℕ) : ℝ := 4 * K.Λ * K.q n * Real.exp K.B

/-- The test of the proof of `p:pair`. -/
noncomputable def pairF (K : Cst) (X Y : Finset (Fin n)) (tx : Fin n → ℕ) : Test (Pr n) :=
  fun P t e => min 1 (pairG K X Y tx P t e / pairN K n)

theorem pairG_eq (K : Cst) (P : Course (Pr n)) (t : ℕ) {x k : Fin n} (h : x ≠ k) :
    pairG K X Y tx P t s(x, k) = pairA K X Y tx P t x k + pairA K X Y tx P t k x := by
  have e : univ.filter (fun p : Fin n × Fin n => s(p.1, p.2) = s(x, k)) = {(x, k), (k, x)} := by
    ext ⟨a, b⟩
    simp
  rw [pairG, e, sum_pair]
  simp [h]

theorem pairG_sum (K : Cst) (P : Course (Pr n)) (t : ℕ) (S : Finset (Pr n)) :
    ∑ e ∈ S, pairG K X Y tx P t e = ∑ x, ∑ k, if s(x, k) ∈ S then pairA K X Y tx P t x k else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun x k => if s(x, k) ∈ S then pairA K X Y tx P t x k else 0), ← sum_filter]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun p : Fin n × Fin n => s(p.1, p.2) ∈ S) (t := S)
    (g := fun p => s(p.1, p.2)) fun p hp => (mem_filter.1 hp).2]
  refine sum_congr rfl fun e he => ?_
  rw [pairG, filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl; exact ⟨he, rfl⟩
  · exact fun h => h.2

theorem pairG_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (e : Pr n) : 0 ≤ pairG K X Y tx P t e :=
  sum_nonneg fun p _ => pairA_nonneg K P t p.1 p.2

theorem pairN_nonneg (K : Cst) (n : ℕ) : 0 ≤ pairN K n := by
  have := pair_Λ_pos K
  unfold pairN
  positivity

theorem pairF_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (e : Pr n) : 0 ≤ pairF K X Y tx P t e :=
  le_min zero_le_one (div_nonneg (pairG_nonneg K P t e) (pairN_nonneg K n))

theorem pairF_abs (K : Cst) (P : Course (Pr n)) (t : ℕ) (e : Pr n) : |pairF K X Y tx P t e| ≤ 1 := by
  rw [abs_of_nonneg (pairF_nonneg K P t e)]
  exact min_le_left _ _

theorem pairF_adapted (K : Cst) (X Y : Finset (Fin n)) (tx : Fin n → ℕ) : Adapted (pairF K X Y tx) := by
  intro P P' t h
  have h1 : redAt P t = redAt P' t := redAt_congr h
  have h2 : op P t = op P' t := Calibration.opn_congr _ h
  have h3 : ∀ x y, Dt K P t x y = Dt K P' t x y := by
    intro x y
    refine sum_congr rfl fun s hs => ?_
    unfold gs gw
    rw [h s (mem_range.1 hs)]
  have h4 : ∀ x y, Wt K P t x y = Wt K P' t x y := by
    intro x y
    unfold Wt Qt
    simp only [h3]
  funext e
  unfold pairF pairG pairA pairU pairH Nt
  simp only [h1, h2, h4]

/-! ### Bounds before the time `T` -/

theorem pairU_le (hB : Basic0 K P T) (hβ : K.βn n ≤ 2 * K.β) {t : ℕ} (ht : t ≤ T) (x y : Fin n) :
    pairU K X Y tx P t x y ≤ 2 * Real.exp K.B := by
  have h1 := pairM_le (X := X) (Y := Y) (tx := tx) t x y
  have h2 := pairM_le (X := X) (Y := Y) (tx := tx) t y x
  exact mul_le_mul (by linarith) (pairH_le hB hβ ht x y) (pairH_nonneg K P t x y) zero_le_two

theorem pairA_le (hB : Basic0 K P T) (hβ : K.βn n ≤ 2 * K.β) {t : ℕ} (ht : t ≤ T) (x k : Fin n) :
    pairA K X Y tx P t x k ≤ pairN K n / 2 := by
  have h1 : pairA K X Y tx P t x k ≤ (Nt P t k).card • (2 * Real.exp K.B) :=
    sum_le_card_nsmul _ _ _ fun y _ => pairU_le hB hβ ht x y
  rw [nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right (hB.deg t ht k) (by positivity : 0 ≤ 2 * Real.exp K.B)
  unfold pairN
  linarith

/-- Before the time `T` the cut-off at `1` has no effect. -/
theorem pairF_eq (hB : Basic0 K P T) (hβ : K.βn n ≤ 2 * K.β) (hq : 0 < K.q n) {t : ℕ} (ht : t ≤ T) {e : Pr n}
    (he : e ∈ op P t) : pairF K X Y tx P t e = pairG K X Y tx P t e / pairN K n := by
  have hN : 0 < pairN K n := by
    have := pair_Λ_pos K
    unfold pairN
    positivity
  induction e using Sym2.ind with
  | _ x k =>
    refine min_eq_right ((div_le_one hN).2 ?_)
    rw [pairG_eq K P t (pair_ne_of_op he)]
    have h1 := pairA_le (X := X) (Y := Y) (tx := tx) hB hβ ht x k
    have h2 := pairA_le (X := X) (Y := Y) (tx := tx) hB hβ ht k x
    linarith

/-! ### The movement of the test -/

theorem pair_sum_diff {α : Type*} [DecidableEq α] (A A' : Finset α) (f f' : α → ℝ) {c d : ℝ}
    (h : ∀ y ∈ A, |f y| ≤ c) (h' : ∀ y ∈ A', |f' y| ≤ c) (hd : ∀ y ∈ A, |f' y - f y| ≤ d) (hd0 : 0 ≤ d) :
    |∑ y ∈ A', f' y - ∑ y ∈ A, f y| ≤ (A \ A').card * c + (A' \ A).card * c + A.card * d := by
  have e : ∑ y ∈ A', f' y - ∑ y ∈ A, f y =
      ∑ y ∈ A' \ A, f' y - ∑ y ∈ A \ A', f y + ∑ y ∈ A ∩ A', (f' y - f y) := by
    rw [← sum_inter_add_sum_sdiff A' A f', ← sum_inter_add_sum_sdiff A A' f, sum_sub_distrib, inter_comm A' A]
    ring
  have h1 : |∑ y ∈ A' \ A, f' y| ≤ (A' \ A).card * c := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y hy => h' y (mem_sdiff.1 hy).1
  have h2 : |∑ y ∈ A \ A', f y| ≤ (A \ A').card * c := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y hy => h y (mem_sdiff.1 hy).1
  have h3 : |∑ y ∈ A ∩ A', (f' y - f y)| ≤ A.card * d := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ d fun y hy => hd y (mem_inter.1 hy).1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_left) hd0
  rw [e]
  have h4 := abs_add_le (∑ y ∈ A' \ A, f' y - ∑ y ∈ A \ A', f y) (∑ y ∈ A ∩ A', (f' y - f y))
  have h5 := abs_sub (∑ y ∈ A' \ A, f' y) (∑ y ∈ A \ A', f y)
  linarith

/-- The number of the vertices `y` whose time `t_y` ends in turn `t`. -/
def pairEnd (tx : Fin n → ℕ) (t : ℕ) : ℕ := (univ.filter fun y => tx y = t + 1).card

theorem pairEnd_sum (tx : Fin n → ℕ) (T : ℕ) : ∑ t ∈ range T, pairEnd tx t ≤ n := by
  have h : ∑ t ∈ range T, pairEnd tx t = ∑ y : Fin n, ∑ t ∈ range T, if tx y = t + 1 then 1 else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by rw [pairEnd, card_filter]
  rw [h]
  calc _ ≤ ∑ _y : Fin n, 1 := by
        refine sum_le_sum fun y _ => ?_
        rw [← card_filter, card_le_one]
        intro a ha b hb
        have h1 := (mem_filter.1 ha).2
        have h2 := (mem_filter.1 hb).2
        omega
    _ = n := by simp

theorem pairM_step (t : ℕ) (x y : Fin n) : |pairM X Y tx (t + 1) x y - pairM X Y tx t x y| ≤ pairEnd tx t := by
  by_cases h : tx x = t + 1
  · have h1 : (1 : ℝ) ≤ pairEnd tx t := by
      exact_mod_cast card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ x, h⟩⟩
    refine le_trans ?_ h1
    unfold pairM
    split_ifs <;> norm_num
  · have h1 : t + 1 < tx x ↔ t < tx x := by omega
    unfold pairM
    simp only [h1, sub_self, abs_zero]
    exact Nat.cast_nonneg _

/-- The weights grow slowly. -/
theorem pair_Wt_step (hB : Basic0 K P T) (hβ : K.βn n ≤ 2 * K.β)
    (hq : K.βn n * (K.C₀ ^ 2 * (2 * K.q n) / n) ≤ 1) {t : ℕ} (ht : t < T) (x y : Fin n) :
    Wt K P (t + 1) x y - Wt K P t x y ≤ Real.exp K.B * (8 * K.β * K.C₀ ^ 2 * K.q n / n) := by
  have hβ0 := pair_βn_nonneg K n
  have hd0 := sub_nonneg.2 (pair_Qt_mono K P x y t.le_succ)
  have hd1 := pair_Qt_step hB ht x y
  simp only at hd0
  have h1 := (pairFree_le P t x).trans (pair_free_card hB ht)
  have h2 := (pairFree_le P t y).trans (pair_free_card hB ht)
  have h3 : (pairFree P t x : ℝ) + pairFree P t y ≤ 2 * K.q n := by exact_mod_cast (by omega : _ ≤ 2 * K.q n)
  have hd2 : Qt K P (t + 1) x y - Qt K P t x y ≤ K.C₀ ^ 2 * (2 * K.q n) / n := hd1.trans (by gcongr)
  have hd3 := mul_le_mul_of_nonneg_left hd2 hβ0
  have hd4 : K.βn n * (K.C₀ ^ 2 * (2 * K.q n) / n) ≤ 2 * K.β * (K.C₀ ^ 2 * (2 * K.q n) / n) :=
    mul_le_mul_of_nonneg_right hβ (by positivity)
  have hz := mul_nonneg hβ0 hd0
  have h4 := pair_exp_le hz (hd3.trans hq)
  have e : Wt K P (t + 1) x y = Wt K P t x y * Real.exp (K.βn n * (Qt K P (t + 1) x y - Qt K P t x y)) := by
    unfold Wt
    rw [← Real.exp_add]
    congr 1; ring
  set z := K.βn n * (Qt K P (t + 1) x y - Qt K P t x y)
  have h5 : z ^ 2 ≤ z := by nlinarith [hd3.trans hq]
  have h6 : Real.exp z - 1 ≤ 8 * K.β * K.C₀ ^ 2 * K.q n / n := by
    have : 8 * K.β * K.C₀ ^ 2 * K.q n / n = 2 * (2 * K.β * (K.C₀ ^ 2 * (2 * K.q n) / n)) := by ring
    rw [this]; linarith
  rw [e, ← mul_sub_one]
  have h7 : 0 ≤ Real.exp z - 1 := sub_nonneg.2 (Real.one_le_exp hz)
  exact mul_le_mul (pair_Wt_le hB hβ ht.le x y) h6 h7 (Real.exp_pos _).le

/-- `pairA` as a sum over the threats. -/
theorem pairA_eq (K : Cst) (P : Course (Pr n)) (t : ℕ) (x k : Fin n) : pairA K X Y tx P t x k =
    ∑ y ∈ Nt P t k ∩ Ot P t x, (pairM X Y tx t x y + pairM X Y tx t y x) * Wt K P t x y := by
  unfold pairA
  rw [← sum_subset (inter_subset_left (s₂ := Ot P t x))]
  · refine sum_congr rfl fun y hy => ?_
    rw [pairU, pairH, ite_eq_left (pair_mem_Ot.1 (mem_inter.1 hy).2)]
  · intro y hy hy'
    rw [pairU, pairH, ite_eq_right, mul_zero]
    exact fun h => hy' (mem_inter.2 ⟨hy, pair_mem_Ot.2 h⟩)

theorem pairA_step (hB : Basic K P T) (hβ : K.βn n ≤ 2 * K.β)
    (hq : K.βn n * (K.C₀ ^ 2 * (2 * K.q n) / n) ≤ 1) {t : ℕ} (ht : t < T) {x k : Fin n}
    (ho : s(x, k) ∈ op P (t + 1)) :
    |pairA K X Y tx P (t + 1) x k - pairA K X Y tx P t x k| ≤
      3 * K.q n / Real.log n ^ 2 * (2 * Real.exp K.B) + 1 * (2 * Real.exp K.B) +
        K.Λ * K.q n * (2 * pairEnd tx t * Real.exp K.B + 2 * (Real.exp K.B * (8 * K.β * K.C₀ ^ 2 * K.q n / n))) := by
  have hE := (Real.exp_pos K.B).le
  have hβ0 := K.β_gt
  have hm : ∀ t y, 0 ≤ pairM X Y tx t x y + pairM X Y tx t y x := fun t y =>
    add_nonneg (pairM_nonneg t x y) (pairM_nonneg t y x)
  have hm2 : ∀ t y, pairM X Y tx t x y + pairM X Y tx t y x ≤ 2 := fun t y => by
    linarith [pairM_le (X := X) (Y := Y) (tx := tx) t x y, pairM_le (X := X) (Y := Y) (tx := tx) t y x]
  have hd0 : 0 ≤ 2 * pairEnd tx t * Real.exp K.B + 2 * (Real.exp K.B * (8 * K.β * K.C₀ ^ 2 * K.q n / n)) := by
    positivity
  have hb : ∀ t' ≤ T, ∀ y, |(pairM X Y tx t' x y + pairM X Y tx t' y x) * Wt K P t' x y| ≤ 2 * Real.exp K.B := by
    intro t' ht' y
    rw [abs_of_nonneg (mul_nonneg (hm t' y) (pair_Wt_pos K P t' x y).le)]
    exact mul_le_mul (hm2 t' y) (pair_Wt_le hB.toBasic0 hβ ht' x y) (pair_Wt_pos K P t' x y).le zero_le_two
  rw [pairA_eq, pairA_eq]
  refine (pair_sum_diff (Nt P t k ∩ Ot P t x) (Nt P (t + 1) k ∩ Ot P (t + 1) x) _ _
    (fun y _ => hb t ht.le y) (fun y _ => hb (t + 1) ht y)
    (d := 2 * pairEnd tx t * Real.exp K.B + 2 * (Real.exp K.B * (8 * K.β * K.C₀ ^ 2 * K.q n / n))) ?_ hd0).trans ?_
  · intro y _
    have h1 := pairM_step (X := X) (Y := Y) (tx := tx) t x y
    have h2 := pairM_step (X := X) (Y := Y) (tx := tx) t y x
    have h3 := pair_Wt_step hB.toBasic0 hβ hq ht x y
    have h4 := sub_nonneg.2 (pair_Wt_mono K P x y t.le_succ)
    simp only at h4
    have h5 := pair_Wt_le hB.toBasic0 hβ (t := t + 1) ht x y
    have h6 := pair_Wt_pos K P (t + 1) x y
    have e : (pairM X Y tx (t + 1) x y + pairM X Y tx (t + 1) y x) * Wt K P (t + 1) x y -
        (pairM X Y tx t x y + pairM X Y tx t y x) * Wt K P t x y =
        ((pairM X Y tx (t + 1) x y - pairM X Y tx t x y) + (pairM X Y tx (t + 1) y x - pairM X Y tx t y x)) *
          Wt K P (t + 1) x y + (pairM X Y tx t x y + pairM X Y tx t y x) * (Wt K P (t + 1) x y - Wt K P t x y) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos h6]
      refine mul_le_mul ((abs_add_le _ _).trans ?_) h5 h6.le (by positivity)
      linarith
    · rw [abs_of_nonneg (mul_nonneg (hm t y) h4)]
      exact mul_le_mul (hm2 t y) h3 h4 zero_le_two
  · have h1 := hB.move t ht x k ho
    have h2 : (((Nt P (t + 1) k ∩ Ot P (t + 1) x) \ (Nt P t k ∩ Ot P t x)).card : ℝ) ≤ 1 := by
      exact_mod_cast hB.move' t ht x k
    have h3 : ((Nt P t k ∩ Ot P t x).card : ℝ) ≤ K.Λ * K.q n :=
      le_trans (by exact_mod_cast card_le_card inter_subset_left) (hB.deg t ht.le k)
    have hE2 : 0 ≤ 2 * Real.exp K.B := by positivity
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 hE2) (mul_le_mul_of_nonneg_right h2 hE2))
      (mul_le_mul_of_nonneg_right h3 hd0)

/-- The movement of the test in one turn. -/
theorem pairF_step (hB : Basic K P T) (hβ : K.βn n ≤ 2 * K.β) (hq0 : 0 < K.q n)
    (hq : K.βn n * (K.C₀ ^ 2 * (2 * K.q n) / n) ≤ 1) {t : ℕ} (ht : t < T) {e : Pr n} (he : e ∈ op P (t + 1)) :
    |pairF K X Y tx P (t + 1) e - pairF K X Y tx P t e| ≤
      (3 / Real.log n ^ 2 + 1 / K.q n) / K.Λ + pairEnd tx t + 8 * K.β * K.C₀ ^ 2 * K.q n / n := by
  have hN : 0 < pairN K n := by
    have := pair_Λ_pos K
    unfold pairN
    positivity
  have h0 := pair_Λ_pos K
  have hq' : (0 : ℝ) < K.q n := by exact_mod_cast hq0
  have hE := Real.exp_pos K.B
  have h1 : |pairF K X Y tx P (t + 1) e - pairF K X Y tx P t e| ≤
      |pairG K X Y tx P (t + 1) e - pairG K X Y tx P t e| / pairN K n := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, ← sub_div, abs_div, abs_of_pos hN]
    exact max_le (by positivity) le_rfl
  refine h1.trans ?_
  rw [div_le_iff₀ hN]
  induction e using Sym2.ind with
  | _ x k =>
    have hxk := pair_ne_of_op he
    have h2 := pairA_step (X := X) (Y := Y) (tx := tx) hB hβ hq ht he
    have h3 := pairA_step (X := X) (Y := Y) (tx := tx) hB hβ hq ht (x := k) (k := x) (by rwa [Sym2.eq_swap])
    rw [pairG_eq K P _ hxk, pairG_eq K P _ hxk]
    have h4 := abs_add_le (pairA K X Y tx P (t + 1) x k - pairA K X Y tx P t x k)
      (pairA K X Y tx P (t + 1) k x - pairA K X Y tx P t k x)
    have e1 : pairA K X Y tx P (t + 1) x k + pairA K X Y tx P (t + 1) k x -
        (pairA K X Y tx P t x k + pairA K X Y tx P t k x) =
      pairA K X Y tx P (t + 1) x k - pairA K X Y tx P t x k +
        (pairA K X Y tx P (t + 1) k x - pairA K X Y tx P t k x) := by ring
    rw [e1]
    refine (h4.trans (add_le_add h2 h3)).trans (le_of_eq ?_)
    unfold pairN
    field_simp
    ring

/-- The movement of the test in all turns together. -/
theorem pairF_Vsum (hB : Basic K P T) (hn : 0 < n) (hβ : K.βn n ≤ 2 * K.β) (hq0 : 0 < K.q n)
    (hq : K.βn n * (K.C₀ ^ 2 * (2 * K.q n) / n) ≤ 1) (hL : 0 < Real.log n) (hL2 : Real.log n ^ 2 ≤ K.q n)
    {t : ℕ} (ht : t ≤ T) :
    Vsum (Erdos778.boardEdges n) P (pairF K X Y tx) t ≤
      (3 + 16 * K.β ^ 2 * K.C₀ ^ 3) * n * K.q n / Real.log n ^ 2 := by
  have h0 := pair_Λ_pos K
  have hC := pair_C₀_pos K
  have hβ0 := K.β_gt
  have hq' : (0 : ℝ) < K.q n := by exact_mod_cast hq0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Vsum_le (Erdos778.boardEdges n) P (pairF K X Y tx) t
    (fun s => (3 / Real.log n ^ 2 + 1 / K.q n) / K.Λ + pairEnd tx s + 8 * K.β * K.C₀ ^ 2 * K.q n / n)
    (fun s _ => by positivity) fun s hs e he => pairF_step hB hβ hq0 hq (hs.trans_le ht) he
  refine h1.trans ?_
  have h2 : ∑ s ∈ range t, (pairEnd tx s : ℝ) ≤ n := by exact_mod_cast pairEnd_sum tx t
  have h3 : (t : ℝ) ≤ K.C₀ * n * K.q n := le_trans (by exact_mod_cast ht) hB.turns
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (3 / Real.log n ^ 2 + 1 / K.q n) / K.Λ)
  have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 8 * K.β * K.C₀ ^ 2 * K.q n / n)
  have e4 : K.C₀ * n * K.q n * ((3 / Real.log n ^ 2 + 1 / K.q n) / K.Λ) =
      3 / 2 * (n * K.q n / Real.log n ^ 2) + 1 / 2 * n := by
    unfold Cst.Λ; field_simp
  have e5 : K.C₀ * n * K.q n * (8 * K.β * K.C₀ ^ 2 * K.q n / n) = 8 * K.β * K.C₀ ^ 3 * n * K.βn n := by
    unfold Cst.βn; field_simp
  have h6 := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 8 * K.β * K.C₀ ^ 3 * n)
  have h7 : (n : ℝ) ≤ n * K.q n / Real.log n ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hL2 hn'.le
  have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 3 / 2 + 16 * K.β ^ 2 * K.C₀ ^ 3)
  have e9 : (3 + 16 * K.β ^ 2 * K.C₀ ^ 3) * n * K.q n / Real.log n ^ 2 =
      3 / 2 * (n * K.q n / Real.log n ^ 2) +
        (3 / 2 + 16 * K.β ^ 2 * K.C₀ ^ 3) * (n * K.q n / Real.log n ^ 2) := by ring
  rw [e4] at h4
  rw [e5] at h5
  rw [e9]
  linarith

end TriangleGame
