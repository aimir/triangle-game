module

public import TriangleGame.Board.PairDef

/-!
# Proposition 2 (`p:pair`) of `part2/finite.tex`: one turn

The sum of the weights `W_t(x,y)` over the open pairs `xy` with `x ∈ X`, `y ∈ Y`, `t < t_x` loses in turn `t` the
weights of the threats (`pairA`), and it grows with the free claims (`pairB`).
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T : ℕ} {X Y : Finset (Fin n)} {tx : Fin n → ℕ}

/-- The ordered pairs that are counted at time `t`. -/
def pairM (X Y : Finset (Fin n)) (tx : Fin n → ℕ) (t : ℕ) (x y : Fin n) : ℝ :=
  if x ∈ X ∧ y ∈ Y ∧ t < tx x then 1 else 0

/-- `W_t(x,y)` if `xy` is open, and `0` otherwise. -/
noncomputable def pairH (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : ℝ :=
  if s(x, y) ∈ op P t then Wt K P t x y else 0

/-- The weight of the pair `xy`, where `xy` and `yx` are counted together. -/
noncomputable def pairU (K : Cst) (X Y : Finset (Fin n)) (tx : Fin n → ℕ) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) :
    ℝ := (pairM X Y tx t x y + pairM X Y tx t y x) * pairH K P t x y

/-- `a_t(x,k) + b_t(x,k)` of the text. -/
noncomputable def pairA (K : Cst) (X Y : Finset (Fin n)) (tx : Fin n → ℕ) (P : Course (Pr n)) (t : ℕ) (x k : Fin n) :
    ℝ := ∑ y ∈ Nt P t k, pairU K X Y tx P t x y

/-- `a'_t(x,k) + b'_t(x,k)` of the text. -/
noncomputable def pairB (K : Cst) (X Y : Finset (Fin n)) (tx : Fin n → ℕ) (P : Course (Pr n)) (t : ℕ) (x k : Fin n) :
    ℝ := ∑ y, Dt K P t k y * pairU K X Y tx P t x y

theorem pairM_nonneg (t : ℕ) (x y : Fin n) : 0 ≤ pairM X Y tx t x y := by
  unfold pairM; split_ifs <;> norm_num

theorem pairM_le (t : ℕ) (x y : Fin n) : pairM X Y tx t x y ≤ 1 := by
  unfold pairM; split_ifs <;> norm_num

theorem pairH_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ pairH K P t x y := by
  unfold pairH
  split_ifs
  · exact (pair_Wt_pos K P t x y).le
  · exact le_rfl

theorem pairH_symm (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : pairH K P t x y = pairH K P t y x := by
  unfold pairH
  rw [Sym2.eq_swap, pair_Wt_symm]

theorem pairH_le (hB : Basic0 K P T) (hβ : K.βn n ≤ 2 * K.β) {t : ℕ} (ht : t ≤ T) (x y : Fin n) :
    pairH K P t x y ≤ Real.exp K.B := by
  unfold pairH
  split_ifs
  · exact pair_Wt_le hB hβ ht x y
  · exact (Real.exp_pos _).le

theorem pairU_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ pairU K X Y tx P t x y :=
  mul_nonneg (add_nonneg (pairM_nonneg t x y) (pairM_nonneg t y x)) (pairH_nonneg K P t x y)

theorem pairA_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ pairA K X Y tx P t x y :=
  sum_nonneg fun z _ => pairU_nonneg K P t x z

/-! ### The threats -/

theorem pair_mem_Nt {t : ℕ} {x y : Fin n} : y ∈ Nt P t x ↔ s(x, y) ∈ redAt P t := by
  simp [Nt, Nb]

theorem pair_mem_Ot {t : ℕ} {x y : Fin n} : y ∈ Ot P t x ↔ s(x, y) ∈ op P t := by
  simp [Ot, Nb]

theorem pair_not_mem_Nt (hB : Basic0 K P T) {t : ℕ} (ht : t ≤ T) (x : Fin n) : x ∉ Nt P t x := by
  rw [pair_mem_Nt]
  intro h
  obtain ⟨s, hs, h1⟩ := mem_image.1 h
  have h2 := hB.legal.maker_mem s ((mem_range.1 hs).trans_le ht)
  rw [h1] at h2
  exact pair_ne_of_op h2 rfl

/-- After Maker's play `ab` the pairs `ay` with `y ∈ N(b)` are closed. -/
theorem pair_threat (hB : Basic0 K P T) {t : ℕ} (ht : t < T) {a b y : Fin n} (hm : (P t).m = s(a, b))
    (hy : y ∈ Nt P t b) (ho : s(a, y) ∈ op P t) : s(a, y) ∉ op P (t + 1) := by
  have hT := hB.turn t ht
  refine pair_closed t.lt_succ_self (mem_insert_of_mem ?_)
  rw [hT.cl_eq]
  refine mem_union_left _ (hT.thr_sub ?_)
  exact mem_filter.2 ⟨ho, a, b, y, hm, rfl, pair_mem_Nt.1 hy⟩

/-- The indicator of the ordered pairs that are closed by threats, if Maker plays `ab` at time `t`. -/
def pairThr (P : Course (Pr n)) (t : ℕ) (a b x y : Fin n) : ℝ :=
  (if x = a ∧ y ∈ Nt P t b then 1 else 0) + (if y = a ∧ x ∈ Nt P t b then 1 else 0) +
    ((if x = b ∧ y ∈ Nt P t a then 1 else 0) + (if y = b ∧ x ∈ Nt P t a then 1 else 0))

/-- The change of the weight of one ordered pair in one turn. -/
theorem pair_step (hB : Basic0 K P T) {t : ℕ} (ht : t < T) {a b : Fin n} (hm : (P t).m = s(a, b)) (x y : Fin n) :
    pairH K P (t + 1) x y - pairH K P t x y ≤ -(pairThr P t a b x y * pairH K P t x y) +
      pairH K P t x y * (Real.exp (K.βn n * (Qt K P (t + 1) x y - Qt K P t x y)) - 1) := by
  have hab : a ≠ b := by
    have := hB.legal.maker_mem t ht
    rw [hm] at this
    exact pair_ne_of_op this
  have hexp : 1 ≤ Real.exp (K.βn n * (Qt K P (t + 1) x y - Qt K P t x y)) := by
    refine Real.one_le_exp (mul_nonneg (pair_βn_nonneg K n) (sub_nonneg.2 (pair_Qt_mono K P x y t.le_succ)))
  by_cases h0 : s(x, y) ∈ op P t
  · have hxy : x ≠ y := pair_ne_of_op h0
    have hm' : (P t).m = s(b, a) := hm.trans Sym2.eq_swap
    have h0' : s(y, x) ∈ op P t := by rwa [Sym2.eq_swap]
    have hbb := pair_not_mem_Nt hB ht.le b
    have haa := pair_not_mem_Nt hB ht.le a
    have hW := pair_Wt_pos K P t x y
    by_cases h1 : s(x, y) ∈ op P (t + 1)
    · have h1' : s(y, x) ∈ op P (t + 1) := by rwa [Sym2.eq_swap]
      have e1 : pairThr P t a b x y = 0 := by
        unfold pairThr
        rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right]
        · norm_num
        · rintro ⟨rfl, h⟩; exact pair_threat hB ht hm' h h0' h1'
        · rintro ⟨rfl, h⟩; exact pair_threat hB ht hm' h h0 h1
        · rintro ⟨rfl, h⟩; exact pair_threat hB ht hm h h0' h1'
        · rintro ⟨rfl, h⟩; exact pair_threat hB ht hm h h0 h1
      have e2 : Wt K P (t + 1) x y =
          Wt K P t x y * Real.exp (K.βn n * (Qt K P (t + 1) x y - Qt K P t x y)) := by
        unfold Wt
        rw [← Real.exp_add]
        congr 1; ring
      rw [e1, pairH, pairH, ite_eq_left h0, ite_eq_left h1, e2]
      apply le_of_eq; ring
    · have e1 : pairThr P t a b x y ≤ 1 := by
        unfold pairThr
        split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 <;> norm_num
        all_goals exfalso; aesop
      rw [pairH, pairH, ite_eq_left h0, ite_eq_right h1]
      have := mul_le_mul_of_nonneg_right e1 hW.le
      have := mul_nonneg hW.le (sub_nonneg.2 hexp)
      linarith
  · have h1 : s(x, y) ∉ op P (t + 1) := fun h => h0 (pair_op_anti P t.le_succ h)
    rw [pairH, pairH, ite_eq_right h0, ite_eq_right h1]
    simp

theorem pair_sum_row (S : Finset (Fin n)) (a : Fin n) (f : Fin n → Fin n → ℝ) :
    ∑ x, ∑ y, (if x = a ∧ y ∈ S then 1 else 0) * f x y = ∑ y ∈ S, f a y := by
  rw [sum_eq_single a]
  · simp [ite_mul]
  · intro x _ hx
    simp [hx]
  · simp

theorem pair_sum_col (S : Finset (Fin n)) (a : Fin n) (f : Fin n → Fin n → ℝ) :
    ∑ x, ∑ y, (if y = a ∧ x ∈ S then 1 else 0) * f x y = ∑ y ∈ S, f y a := by
  rw [sum_comm]
  exact pair_sum_row S a fun x y => f y x

/-- The weights that are lost by the threats after Maker's play `ab`. -/
theorem pair_lost (K : Cst) (P : Course (Pr n)) (t : ℕ) (a b : Fin n) :
    ∑ x, ∑ y, pairM X Y tx t x y * (pairThr P t a b x y * pairH K P t x y) =
      pairA K X Y tx P t a b + pairA K X Y tx P t b a := by
  have h : ∀ x y, pairM X Y tx t x y * (pairThr P t a b x y * pairH K P t x y) =
      (if x = a ∧ y ∈ Nt P t b then 1 else 0) * (pairM X Y tx t x y * pairH K P t x y) +
      (if y = a ∧ x ∈ Nt P t b then 1 else 0) * (pairM X Y tx t x y * pairH K P t x y) +
      ((if x = b ∧ y ∈ Nt P t a then 1 else 0) * (pairM X Y tx t x y * pairH K P t x y) +
      (if y = b ∧ x ∈ Nt P t a then 1 else 0) * (pairM X Y tx t x y * pairH K P t x y)) := by
    intro x y; unfold pairThr; ring
  simp only [h, sum_add_distrib, pair_sum_row, pair_sum_col]
  unfold pairA pairU
  simp only [add_mul, sum_add_distrib]
  simp only [pairH_symm K P t _ a, pairH_symm K P t _ b]

/-! ### The free claims -/

/-- `exp z - 1 ≤ z + z²` for `0 ≤ z ≤ 1`. -/
theorem pair_exp_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : Real.exp z - 1 ≤ z + z ^ 2 := by
  have := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, h1⟩))
  linarith [this.2]

/-- The part of the growth of the weights that has to be balanced by the threats. -/
theorem pair_main (K : Cst) (P : Course (Pr n)) (t : ℕ) :
    ∑ x, ∑ y, pairM X Y tx t x y * pairH K P t x y *
        ∑ z, (pairD K P t x z * Dt K P t y z + Dt K P t x z * pairD K P t y z) =
      ∑ x, ∑ z, pairD K P t x z * pairB K X Y tx P t x z := by
  have e1 : ∑ x, ∑ y, pairM X Y tx t x y * pairH K P t x y * ∑ z, pairD K P t x z * Dt K P t y z =
      ∑ x, ∑ z, pairD K P t x z * ∑ y, Dt K P t z y * (pairM X Y tx t x y * pairH K P t x y) := by
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    rw [pair_Dt_symm K P t z y]; ring
  have e2 : ∑ x, ∑ y, pairM X Y tx t x y * pairH K P t x y * ∑ z, Dt K P t x z * pairD K P t y z =
      ∑ x, ∑ z, pairD K P t x z * ∑ y, Dt K P t z y * (pairM X Y tx t y x * pairH K P t x y) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    rw [pair_Dt_symm K P t z y, pairH_symm K P t y x]; ring
  simp only [sum_add_distrib, mul_add]
  rw [e1, e2, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_add, ← sum_add_distrib, pairB]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  unfold pairU; ring

/-- The error of one turn. -/
noncomputable def pairC₁ (K : Cst) : ℝ := Real.exp K.B * (2 * K.C₀ ^ 2 * (2 * K.β) ^ 2 + 8 * K.C₀ ^ 4 * (2 * K.β) ^ 3)

theorem pair_third (hB : Basic0 K P T) {t : ℕ} (ht : t < T) :
    ∑ x, ∑ y, ∑ z, pairD K P t x z * pairD K P t y z ≤ 2 * K.C₀ ^ 2 * (K.q n : ℝ) ^ 2 := by
  have e : ∑ x, ∑ y, ∑ z, pairD K P t x z * pairD K P t y z = ∑ z, (∑ x, pairD K P t z x) ^ 2 := by
    have : ∀ x, ∑ y, ∑ z, pairD K P t x z * pairD K P t y z = ∑ z, ∑ y, pairD K P t x z * pairD K P t y z :=
      fun x => sum_comm
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [pairD_symm K P t x z, pairD_symm K P t y z]
  rw [e]
  calc ∑ z, (∑ x, pairD K P t z x) ^ 2 ≤ ∑ z, (K.C₀ * pairFree P t z) ^ 2 :=
        sum_le_sum fun z _ => pow_le_pow_left₀ (sum_nonneg fun x _ => pairD_nonneg K P t z x) (pairD_sum_le hB ht z) 2
    _ = K.C₀ ^ 2 * ∑ z, (pairFree P t z : ℝ) ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    _ ≤ K.C₀ ^ 2 * (2 * (K.q n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (pairFree_sum_sq hB ht) (sq_nonneg _)
    _ = _ := by ring

theorem pair_square (hB : Basic0 K P T) (hn : 0 < n) {t : ℕ} (ht : t < T) :
    ∑ x, ∑ y, (Qt K P (t + 1) x y - Qt K P t x y) ^ 2 ≤ 8 * K.C₀ ^ 4 * K.βn n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∑ x, ∑ y, (Qt K P (t + 1) x y - Qt K P t x y) ^ 2
      ≤ ∑ x : Fin n, ∑ y : Fin n, 2 * K.C₀ ^ 4 / (n : ℝ) ^ 2 *
          ((pairFree P t x : ℝ) ^ 2 + (pairFree P t y : ℝ) ^ 2) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        refine (pow_le_pow_left₀ (sub_nonneg.2 (pair_Qt_mono K P x y t.le_succ)) (pair_Qt_step hB ht x y) 2).trans ?_
        have : (K.C₀ ^ 2 * (pairFree P t x + pairFree P t y) / n) ^ 2 =
          K.C₀ ^ 4 / (n : ℝ) ^ 2 * ((pairFree P t x : ℝ) + pairFree P t y) ^ 2 := by ring
        rw [this]
        have h1 : ((pairFree P t x : ℝ) + pairFree P t y) ^ 2 ≤
            2 * ((pairFree P t x : ℝ) ^ 2 + (pairFree P t y : ℝ) ^ 2) := by
          nlinarith [sq_nonneg ((pairFree P t x : ℝ) - pairFree P t y)]
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq (by ring))
    _ = 4 * K.C₀ ^ 4 / n * ∑ x, (pairFree P t x : ℝ) ^ 2 := by
        simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring
    _ ≤ 4 * K.C₀ ^ 4 / n * (2 * (K.q n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (pairFree_sum_sq hB ht) (by positivity)
    _ = _ := by unfold Cst.βn; ring

/-- The growth of the weights in one turn. -/
theorem pair_growth (hB : Basic0 K P T) (hn : 0 < n) (hβ : K.βn n ≤ 2 * K.β)
    (hq : K.βn n * (K.C₀ ^ 2 * (2 * K.q n) / n) ≤ 1) {t : ℕ} (ht : t < T) :
    ∑ x, ∑ y, pairM X Y tx t x y * (pairH K P t x y *
      (Real.exp (K.βn n * (Qt K P (t + 1) x y - Qt K P t x y)) - 1)) ≤
    K.βn n / n * (∑ x, ∑ z, pairD K P t x z * pairB K X Y tx P t x z) + pairC₁ K := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hβ0 := pair_βn_nonneg K n
  have hC := (pair_C₀_pos K).le
  have hE := (Real.exp_pos K.B).le
  have key : ∀ x y, pairM X Y tx t x y * (pairH K P t x y *
      (Real.exp (K.βn n * (Qt K P (t + 1) x y - Qt K P t x y)) - 1)) ≤
      K.βn n / n * (pairM X Y tx t x y * pairH K P t x y *
        ∑ z, (pairD K P t x z * Dt K P t y z + Dt K P t x z * pairD K P t y z)) +
      (K.βn n / n * Real.exp K.B * (∑ z, pairD K P t x z * pairD K P t y z) +
      Real.exp K.B * K.βn n ^ 2 * (Qt K P (t + 1) x y - Qt K P t x y) ^ 2) := by
    intro x y
    have hd0 := sub_nonneg.2 (pair_Qt_mono K P x y t.le_succ)
    have hd1 := pair_Qt_step hB ht x y
    have hs := pair_Qt_succ K P t x y
    simp only at hd0
    set d := Qt K P (t + 1) x y - Qt K P t x y
    have hd2 : K.βn n * d ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left (hd1.trans ?_) hβ0) hq
      have h1 := (pairFree_le P t x).trans (pair_free_card hB ht)
      have h2 := (pairFree_le P t y).trans (pair_free_card hB ht)
      have h3 : (pairFree P t x : ℝ) + pairFree P t y ≤ 2 * K.q n := by exact_mod_cast (by omega : _ ≤ 2 * K.q n)
      gcongr
    have h1 := pair_exp_le (mul_nonneg hβ0 hd0) hd2
    have h2 : 0 ≤ pairM X Y tx t x y * pairH K P t x y := mul_nonneg (pairM_nonneg t x y) (pairH_nonneg K P t x y)
    have h3 : pairM X Y tx t x y * pairH K P t x y ≤ Real.exp K.B := by
      have := mul_le_mul (pairM_le (X := X) (Y := Y) (tx := tx) t x y) (pairH_le hB hβ ht.le x y)
        (pairH_nonneg K P t x y) zero_le_one
      rwa [one_mul] at this
    have h4 : 0 ≤ ∑ z, pairD K P t x z * pairD K P t y z :=
      sum_nonneg fun z _ => mul_nonneg (pairD_nonneg K P t x z) (pairD_nonneg K P t y z)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1 h2).trans ?_
    have h5 : K.βn n * d = K.βn n / n * ((∑ z, (pairD K P t x z * Dt K P t y z + Dt K P t x z * pairD K P t y z)) +
        ∑ z, pairD K P t x z * pairD K P t y z) := by
      rw [hs, ← sum_add_distrib]; ring
    have h6 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (div_nonneg hβ0 hn'.le) h4)
    have h7 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (K.βn n * d))
    rw [mul_add, h5, ← h5]
    have h8 : pairM X Y tx t x y * pairH K P t x y * (K.βn n * d) =
      K.βn n / n * (pairM X Y tx t x y * pairH K P t x y *
        ∑ z, (pairD K P t x z * Dt K P t y z + Dt K P t x z * pairD K P t y z)) +
      pairM X Y tx t x y * pairH K P t x y * (K.βn n / n * ∑ z, pairD K P t x z * pairD K P t y z) := by
      rw [h5]; ring
    rw [h8]
    have h9 : Real.exp K.B * (K.βn n * d) ^ 2 = Real.exp K.B * K.βn n ^ 2 * d ^ 2 := by ring
    linarith
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => key x y).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have hm := pair_main (X := X) (Y := Y) (tx := tx) K P t
  simp only [sum_add_distrib] at hm
  rw [hm]
  refine add_le_add_right ?_ _
  have h1 := mul_le_mul_of_nonneg_left (pair_third hB ht) (mul_nonneg (div_nonneg hβ0 hn'.le) hE)
  have h2 := mul_le_mul_of_nonneg_left (pair_square hB hn ht) (mul_nonneg hE (sq_nonneg (K.βn n)))
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0 hβ 2) (mul_nonneg hE (by positivity : 0 ≤ 2 * K.C₀ ^ 2))
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0 hβ 3) (mul_nonneg hE (by positivity : 0 ≤ 8 * K.C₀ ^ 4))
  have h5 : K.βn n / n * Real.exp K.B * (2 * K.C₀ ^ 2 * (K.q n : ℝ) ^ 2) =
      Real.exp K.B * (2 * K.C₀ ^ 2) * K.βn n ^ 2 := by
    unfold Cst.βn; ring
  rw [h5] at h1
  have h6 : Real.exp K.B * K.βn n ^ 2 * (8 * K.C₀ ^ 4 * K.βn n) = Real.exp K.B * (8 * K.C₀ ^ 4) * K.βn n ^ 3 := by
    ring
  rw [h6] at h2
  unfold pairC₁
  linarith

/-- One turn of the proof of `p:pair`: the threats after Maker's play `ab` and the free claims. -/
theorem pair_turn (hB : Basic0 K P T) (hn : 0 < n) (hβ : K.βn n ≤ 2 * K.β)
    (hq : K.βn n * (K.C₀ ^ 2 * (2 * K.q n) / n) ≤ 1) {t : ℕ} (ht : t < T) {a b : Fin n} (hm : (P t).m = s(a, b)) :
    ∑ x, ∑ y, pairM X Y tx t x y * (pairH K P (t + 1) x y - pairH K P t x y) ≤
      -(pairA K X Y tx P t a b + pairA K X Y tx P t b a) +
        K.βn n / n * (∑ x, ∑ z, pairD K P t x z * pairB K X Y tx P t x z) + pairC₁ K := by
  have h1 : ∑ x, ∑ y, pairM X Y tx t x y * (pairH K P (t + 1) x y - pairH K P t x y) ≤
      ∑ x, ∑ y, (-(pairM X Y tx t x y * (pairThr P t a b x y * pairH K P t x y)) +
        pairM X Y tx t x y * (pairH K P t x y *
        (Real.exp (K.βn n * (Qt K P (t + 1) x y - Qt K P t x y)) - 1))) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    refine (mul_le_mul_of_nonneg_left (pair_step hB ht hm x y) (pairM_nonneg t x y)).trans (le_of_eq ?_)
    ring
  refine h1.trans ?_
  simp only [sum_add_distrib, sum_neg_distrib]
  rw [pair_lost]
  have := pair_growth (X := X) (Y := Y) (tx := tx) hB hn hβ hq ht
  linarith

end TriangleGame
