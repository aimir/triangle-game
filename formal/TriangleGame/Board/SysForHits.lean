module

public import TriangleGame.Board.SysForFree

/-!
# (S3): the lower bound for the hits
-/

@[expose] public section

open Finset

namespace TriangleGame.SysForAux

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T : ℕ}

/-- What the free claims at `x` predict for the hits of `Y` in the cell `i` (without the factor `β_n / n`). `F t k y`
is the density of the claims `ky`. -/
noncomputable def HP (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (F : ℕ → Fin n → Fin n → ℝ) (x : Fin n)
    (Y : Finset (Fin n)) (i : ℕ) : ℝ :=
  ∑ t ∈ range T, if cl K Z.R P t x = i then
    ∑ k, (if s(x, k) ∈ (P t).free then gs K P t * ∑ y ∈ Ot P t x ∩ Y, F t k y else 0) else 0

/-- The prediction in terms of the kernels. `Δ` is an error of `F`. -/
theorem HP_lower (hB : Basic K P T) {F : ℕ → Fin n → Fin n → ℝ} {Δ : Fin n → Fin n → ℝ} (hΔ : ∀ k y, 0 ≤ Δ k y)
    (hF : ∀ t < T, ∀ k y, Dle K Z.R P T (cl K Z.R P t k - 1) k y - Δ k y ≤ F t k y)
    (x : Fin n) (Y : Finset (Fin n)) (i : ℕ) :
    n * ∑ y ∈ Y, Hi K Z.R P T i x y * Uci K Z P T x y i -
      ∑ k, (∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i j x k) * ∑ y ∈ Y, (Δ k y + if x = y then K.C₀ else 0) ≤
      HP K Z P T F x Y i := by
  have hc := C₀_pos K
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast x.pos.ne'
  -- a single claim
  have h1 : ∀ t < T, cl K Z.R P t x = i → ∀ k,
      ∑ y ∈ Y, Hi K Z.R P T i x y * Dle K Z.R P T (cl K Z.R P t k - 1) k y -
        ∑ y ∈ Y, (Δ k y + if x = y then K.C₀ else 0) ≤ ∑ y ∈ Ot P t x ∩ Y, F t k y := by
    intro t ht hi k
    rw [inter_comm, ← filter_mem_eq_inter, sum_filter, ← sum_sub_distrib]
    refine sum_le_sum fun y _ => ?_
    have h2 := Hi_nonneg K Z.R P T i x y
    have h3 := Hi_le_one K Z.R P T i x y
    have h4 := Dle_nonneg K Z.R P T (cl K Z.R P t k - 1) k y
    have h5 := Dle_le hB Z.R (cl K Z.R P t k - 1) k y
    have h6 := hF t ht k y
    have h7 := hΔ k y
    have h8 : Hi K Z.R P T i x y * Dle K Z.R P T (cl K Z.R P t k - 1) k y ≤ Dle K Z.R P T (cl K Z.R P t k - 1) k y :=
      mul_le_of_le_one_left h4 h3
    by_cases hy : y ∈ Ot P t x
    · rw [ite_eq_left hy]
      split_ifs <;> linarith
    · rw [ite_eq_right hy]
      by_cases hxy : x = y
      · rw [ite_eq_left hxy]; linarith
      · have h9 : Hi K Z.R P T i x y = 0 := by
          by_contra h
          exact hy (open_of_Hi hxy ht.le hi.le h)
        rw [ite_eq_right hxy, h9]; linarith
  -- all claims
  have h2 : ∑ k, ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i j x k *
      (∑ y ∈ Y, Hi K Z.R P T i x y * Dle K Z.R P T (j - 1) k y - ∑ y ∈ Y, (Δ k y + if x = y then K.C₀ else 0)) ≤
      HP K Z P T F x Y i := by
    simp only [sum_Dij_mul hB x _ i fun j =>
      ∑ y ∈ Y, Hi K Z.R P T i x y * Dle K Z.R P T (j - 1) _ y - ∑ y ∈ Y, (Δ _ y + if x = y then K.C₀ else 0)]
    unfold HP
    rw [sum_comm]
    refine sum_le_sum fun t ht => ?_
    by_cases hi : cl K Z.R P t x = i
    · rw [ite_eq_left hi]
      refine sum_le_sum fun k _ => ?_
      by_cases h : s(x, k) ∈ (P t).free
      · rw [ite_eq_left ⟨h, hi⟩, ite_eq_left h]
        exact mul_le_mul_of_nonneg_left (h1 t (mem_range.1 ht) hi k) (gs_nonneg K P t)
      · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h]
    · rw [ite_eq_right hi]
      exact (sum_eq_zero fun k _ => ite_eq_right fun h' => hi h'.2).le
  refine le_trans (le_of_eq ?_) h2
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · unfold Uci
    simp only [mul_sum, sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
    field_simp
  · exact sum_congr rfl fun k _ => sum_mul _ _ _

/-- The lower bound for the hits of `Y` by the plays at the vertices of `A`, for all cells `≤ i` together. `E₁` is an
error for each cell, `v` is the error of the step to the averages. -/
theorem hits_lower (hB : Basic K P T) (hb1 : K.β ≤ K.βn n) (hb2 : K.βn n ≤ 4 * K.β) (hn : 0 < n) (A Y : Finset (Fin n))
    {F : ℕ → Fin n → Fin n → ℝ} {Δ : Fin n → Fin n → ℝ} (hΔ : ∀ k y, 0 ≤ Δ k y)
    (hF : ∀ t < T, ∀ k y, Dle K Z.R P T (cl K Z.R P t k - 1) k y - Δ k y ≤ F t k y)
    {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) {v : ℕ → Fin n → Fin n → ℝ} (hv : ∀ i x y, 0 ≤ v i x y)
    (huv : ∀ i, ∀ x ∈ A, ∀ y ∈ Y, u i - v i x y ≤ Uci K Z P T x y i) {E₁ : ℝ} (hE₁ : 0 ≤ E₁)
    (hE : ∀ i ∈ Icc 1 (Z.N K), -E₁ ≤ ∑ x ∈ A, (HC K Z P T x Y i - K.βn n / n * HP K Z P T F x Y i))
    {i : ℕ} (hi : i ≤ Z.N K) :
    K.β * (∑ i' ∈ Icc 1 i, u i' * ∑ x ∈ A, ∑ y ∈ Y, Hi K Z.R P T i' x y) -
        (Z.N K * E₁ + 4 * K.β * ∑ x ∈ A, ∑ y ∈ Y, (∑ i' ∈ Icc 1 (Z.N K), v i' x y +
          K.C₀ ^ 2 * (if x = y then 1 else 0) + K.C₀ / n * ∑ k, Δ k y)) ≤
      ∑ i' ∈ Icc 1 i, ∑ x ∈ A, HC K Z P T x Y i' := by
  have hc := C₀_pos K
  have hb0 : 0 ≤ K.β := by linarith [K.β_gt]
  have hbn : 0 ≤ K.βn n := hb0.trans hb1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S₁ := ∑ i' ∈ Icc 1 i, u i' * ∑ x ∈ A, ∑ y ∈ Y, Hi K Z.R P T i' x y with hS₁
  set S₂ := ∑ x ∈ A, ∑ y ∈ Y, (∑ i' ∈ Icc 1 (Z.N K), v i' x y +
          K.C₀ ^ 2 * (if x = y then 1 else 0) + K.C₀ / n * ∑ k, Δ k y) with hS₂
  -- the sum of the predictions
  have h1 : ∀ x ∈ A, ∑ i' ∈ Icc 1 i, u i' * ∑ y ∈ Y, Hi K Z.R P T i' x y -
      ∑ y ∈ Y, (∑ i' ∈ Icc 1 (Z.N K), v i' x y + K.C₀ ^ 2 * (if x = y then 1 else 0) + K.C₀ / n * ∑ k, Δ k y) ≤
      ∑ i' ∈ Icc 1 i, 1 / n * HP K Z P T F x Y i' := by
    intro x hx
    have h2 : ∀ i' ∈ Icc 1 i, u i' * ∑ y ∈ Y, Hi K Z.R P T i' x y - ∑ y ∈ Y, v i' x y -
        1 / n * ∑ k, (∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i' j x k) * ∑ y ∈ Y, (Δ k y + if x = y then K.C₀ else 0) ≤
        1 / n * HP K Z P T F x Y i' := by
      intro i' _
      have h3 := mul_le_mul_of_nonneg_left (HP_lower hB hΔ hF x Y i') (by positivity : (0 : ℝ) ≤ 1 / n)
      refine le_trans ?_ h3
      rw [mul_sub, ← mul_assoc, one_div_mul_cancel hn'.ne', one_mul]
      refine sub_le_sub_right ?_ _
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun y hy => ?_
      have h4 := huv i' x hx y hy
      have h5 := Hi_nonneg K Z.R P T i' x y
      have h6 := Hi_le_one K Z.R P T i' x y
      have h7 := hv i' x y
      have h8 := mul_le_mul_of_nonneg_left h4 h5
      have h9 : Hi K Z.R P T i' x y * v i' x y ≤ v i' x y := mul_le_of_le_one_left h7 h6
      linarith
    refine le_trans ?_ (sum_le_sum h2)
    simp only [sum_sub_distrib]
    rw [sub_sub]
    refine sub_le_sub_left ?_ _
    -- the errors
    have h3 : ∑ i' ∈ Icc 1 i, ∑ y ∈ Y, v i' x y ≤ ∑ y ∈ Y, ∑ i' ∈ Icc 1 (Z.N K), v i' x y := by
      rw [sum_comm]
      exact sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hi) fun _ _ _ => hv _ _ _
    have h4 : ∑ i' ∈ Icc 1 i, 1 / (n : ℝ) * ∑ k, (∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i' j x k) *
        ∑ y ∈ Y, (Δ k y + if x = y then K.C₀ else 0) ≤
        ∑ y ∈ Y, (K.C₀ ^ 2 * (if x = y then 1 else 0) + K.C₀ / n * ∑ k, Δ k y) := by
      rw [← mul_sum, sum_comm]
      have h5 : ∀ k, ∑ i' ∈ Icc 1 i, (∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i' j x k) *
          ∑ y ∈ Y, (Δ k y + if x = y then K.C₀ else 0) ≤ K.C₀ * ∑ y ∈ Y, (Δ k y + if x = y then K.C₀ else 0) := by
        intro k
        rw [← sum_mul, sum_Dij hB Z i x k]
        refine mul_le_mul_of_nonneg_right (Dle_le hB _ _ _ _) (sum_nonneg fun y _ => add_nonneg (hΔ _ _) ?_)
        split_ifs
        · exact hc.le
        · exact le_rfl
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => h5 k) (by positivity)).trans (le_of_eq ?_)
      rw [← mul_sum, sum_comm, mul_sum, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      split_ifs <;> field_simp <;> ring
    simp only [sum_add_distrib] at h4 ⊢
    linarith
  have h2 : S₁ - S₂ ≤ ∑ i' ∈ Icc 1 i, ∑ x ∈ A, 1 / n * HP K Z P T F x Y i' := by
    rw [sum_comm (s := Icc 1 i)]
    refine le_trans (le_of_eq ?_) (sum_le_sum h1)
    rw [sum_sub_distrib, hS₁, hS₂]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i' _ => mul_sum _ _ _
  have h3 : -((i : ℝ) * E₁) ≤ ∑ i' ∈ Icc 1 i, ∑ x ∈ A, (HC K Z P T x Y i' - K.βn n / n * HP K Z P T F x Y i') := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i' hi' =>
      hE i' (mem_Icc.2 ⟨(mem_Icc.1 hi').1, (mem_Icc.1 hi').2.trans hi⟩))
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have h4 : ∑ i' ∈ Icc 1 i, ∑ x ∈ A, (HC K Z P T x Y i' - K.βn n / n * HP K Z P T F x Y i') =
      ∑ i' ∈ Icc 1 i, ∑ x ∈ A, HC K Z P T x Y i' -
        K.βn n * ∑ i' ∈ Icc 1 i, ∑ x ∈ A, 1 / n * HP K Z P T F x Y i' := by
    simp only [sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun i' _ => sum_congr rfl fun x _ => by ring
  have h5 := mul_le_mul_of_nonneg_left h2 hbn
  have h6 : 0 ≤ S₁ := sum_nonneg fun i' _ => mul_nonneg (hu _)
    (sum_nonneg fun x _ => sum_nonneg fun y _ => Hi_nonneg _ _ _ _ _ _ _)
  have h7 : 0 ≤ S₂ := sum_nonneg fun x _ => sum_nonneg fun y _ => add_nonneg (add_nonneg
    (sum_nonneg fun _ _ => hv _ _ _) (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => hΔ _ _))
  have h8 : (i : ℝ) * E₁ ≤ Z.N K * E₁ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hE₁
  have h9 : K.β * S₁ ≤ K.βn n * S₁ := mul_le_mul_of_nonneg_right hb1 h6
  have h10 : K.βn n * S₂ ≤ 4 * K.β * S₂ := mul_le_mul_of_nonneg_right hb2 h7
  rw [mul_sub] at h5
  linarith

end TriangleGame.SysForAux
