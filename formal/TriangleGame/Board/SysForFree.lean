module

public import TriangleGame.Board.SysForTab

/-!
# (S3): counting the free claims and the hits, and the lower bound for the free claims
-/

@[expose] public section

open Finset

namespace TriangleGame.SysForAux

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T : ℕ}

/-- The number of the free claims `xy`, `y ∈ Y`, while the clock of `x` is in the cell `i`. -/
noncomputable def FC (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (Y : Finset (Fin n)) (i : ℕ) : ℝ :=
  ∑ t ∈ range T, ∑ y ∈ Y, if s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i then 1 else 0

/-- The number of the hits of `Y` by plays at `x` while the clock of `x` is in the cell `i`. -/
noncomputable def HC (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (Y : Finset (Fin n)) (i : ℕ) : ℝ :=
  ∑ t ∈ range T, if cl K Z.R P t x = i then ((hitBy P t x ∩ Y).card : ℝ) else 0

/-- The free claims and the hits are closed pairs, and no pair is counted twice. -/
theorem count_le (hB : Basic K P T) (x : Fin n) (Y : Finset (Fin n)) (i : ℕ) :
    ∑ i' ∈ Icc 1 i, (FC K Z P T x Y i' + HC K Z P T x Y i') ≤ ∑ y ∈ Y, (1 - Hi K Z.R P T i x y) := by
  classical
  let v : ℕ → Fin n → ℝ := fun t y =>
    (if s(x, y) ∈ (P t).free then 1 else 0) + (if y ∈ hitBy P t x then 1 else 0)
  have h1 : ∑ i' ∈ Icc 1 i, (FC K Z P T x Y i' + HC K Z P T x Y i') =
      ∑ y ∈ Y, ∑ t ∈ range T, if cl K Z.R P t x ≤ i then v t y else 0 := by
    have h2 : ∀ i', FC K Z P T x Y i' + HC K Z P T x Y i' =
        ∑ t ∈ range T, if cl K Z.R P t x = i' then ∑ y ∈ Y, v t y else 0 := by
      intro i'
      unfold FC HC
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : cl K Z.R P t x = i'
      · simp only [h, and_true, ite_true, v, sum_add_distrib]
        congr 1
        rw [sum_boole, inter_comm, ← filter_mem_eq_inter]
      · simp [h]
    simp only [h2]
    rw [sum_comm, sum_comm (s := Y)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_ite_eq]
    have h3 := one_le_cl K Z.R P t x
    by_cases h : cl K Z.R P t x ≤ i
    · simp [h, h3]
    · simp [h]
  rw [h1]
  refine sum_le_sum fun y _ => ?_
  have hv : ∀ t < T, v t y ≠ 0 → s(x, y) ∈ insert (P t).m (P t).cl := by
    intro t ht h
    by_cases h2 : s(x, y) ∈ (P t).free
    · exact free_closed hB ht h2
    · by_cases h3 : y ∈ hitBy P t x
      · exact hit_closed hB ht h3
      · simp [v, h2, h3] at h
  have hv1 : ∀ t < T, v t y ≤ 1 := by
    intro t ht
    by_cases h3 : y ∈ hitBy P t x
    · simp [v, h3, hit_not_free hB ht h3]
    · by_cases h2 : s(x, y) ∈ (P t).free <;> simp [v, h2, h3]
  by_cases h : ∃ s < T, s(x, y) ∈ insert (P s).m (P s).cl ∧ cl K Z.R P s x ≤ i
  · rw [Hi, ite_eq_left h, sub_zero]
    obtain ⟨s, hs, h4, h5⟩ := h
    rw [sum_eq_single_of_mem s (mem_range.2 hs), ite_eq_left h5]
    · exact hv1 s hs
    · intro t ht hne
      by_contra h6
      have h7 : v t y ≠ 0 := fun h8 => h6 (by simp [h8])
      exact hne (closed_once hB (mem_range.1 ht) hs (hv t (mem_range.1 ht) h7) h4)
  · rw [Hi, ite_eq_right h, sub_self]
    refine (sum_eq_zero fun t ht => ?_).le
    split_ifs with h5
    · by_contra h6
      exact h ⟨t, mem_range.1 ht, hv t (mem_range.1 ht) h6, h5⟩
    · rfl

/-- A sum over the claims `xy` with weights that depend on the cells, written with the kernels `D^{ij}`. -/
theorem sum_Dij_mul (hB : Basic K P T) (x : Fin n) (y : Fin n) (i : ℕ) (r : ℕ → ℝ) :
    ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i j x y * r j =
      ∑ t ∈ range T, if s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i then gs K P t * r (cl K Z.R P t y) else 0 := by
  unfold Dij
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  by_cases h : s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i
  · rw [ite_eq_left h, sum_eq_single_of_mem _ (cl_mem hB Z (mem_range.1 ht).le y)]
    · rw [ite_eq_left ⟨h.1, h.2, rfl⟩]
    · intro j _ hj
      rw [ite_eq_right (fun h' => hj h'.2.2.symm), zero_mul]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), zero_mul]

/-- The lower bound for the free claims at one vertex. `m` is the number that the balance contains, `r` the number
that we want to have. -/
theorem FC_lower (hB : Basic K P T) (x : Fin n) (Y : Finset (Fin n)) (i : ℕ) (m : ℕ → Fin n → ℝ) (r : ℕ → ℝ)
    (w : Fin n → ℝ)
    (hm : ∀ t < T, ∀ y ∈ Y, s(x, y) ∈ (P t).free → cl K Z.R P t x = i → r (cl K Z.R P t y) - w y ≤ m t y) :
    (∑ t ∈ range T, ∑ y ∈ Y, if s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i then
        1 - K.βn n * gs K P t * m t y else 0) +
      K.βn n * ∑ y ∈ Y, ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i j x y * (r j - w y) ≤ FC K Z P T x Y i := by
  have hb : 0 ≤ K.βn n := by unfold Cst.βn; positivity
  simp only [sum_Dij_mul hB x _ i]
  unfold FC
  rw [sum_comm (s := Y), mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  by_cases h : s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i
  · simp only [ite_eq_left h]
    have h1 := mul_le_mul_of_nonneg_left (hm t (mem_range.1 ht) y hy h.1 h.2) (mul_nonneg hb (gs_nonneg K P t))
    linarith
  · simp only [ite_eq_right h, mul_zero, add_zero]; exact le_rfl

/-- The lower bound for the free claims in `A × Y`, for all cells `≤ i` together. `E₀` is an error for each cell, `w`
an error for each pair. -/
theorem free_lower (hB : Basic K P T) (hb1 : K.β ≤ K.βn n) (hb2 : K.βn n ≤ 4 * K.β) (A Y : Finset (Fin n))
    (m : Fin n → ℕ → Fin n → ℝ) (r : ℕ → ℕ → ℝ) (w : Fin n → Fin n → ℝ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hr : ∀ i j, 0 ≤ r i j) (hw : ∀ x y, 0 ≤ w x y)
    (hm : ∀ x ∈ A, ∀ t < T, ∀ y ∈ Y, s(x, y) ∈ (P t).free →
      r (cl K Z.R P t x) (cl K Z.R P t y) - w x y ≤ m x t y)
    (hE : ∀ i ∈ Icc 1 (Z.N K), -E₀ ≤ ∑ x ∈ A, ∑ t ∈ range T, ∑ y ∈ Y,
      if s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i then 1 - K.βn n * gs K P t * m x t y else 0)
    {i : ℕ} (hi : i ≤ Z.N K) :
    K.β * (∑ i' ∈ Icc 1 i, ∑ j ∈ Icc 1 (Z.N K), r i' j * ∑ x ∈ A, ∑ y ∈ Y, Dij K Z.R P T i' j x y) -
        (Z.N K * E₀ + 4 * K.β * (K.C₀ * ∑ x ∈ A, ∑ y ∈ Y, w x y)) ≤
      ∑ i' ∈ Icc 1 i, ∑ x ∈ A, FC K Z P T x Y i' := by
  have hc := C₀_pos K
  have hb0 : 0 ≤ K.β := by linarith [K.β_gt]
  have hbn : 0 ≤ K.βn n := hb0.trans hb1
  set S₁ := ∑ i' ∈ Icc 1 i, ∑ j ∈ Icc 1 (Z.N K), r i' j * ∑ x ∈ A, ∑ y ∈ Y, Dij K Z.R P T i' j x y with hS₁
  set S₂ := ∑ x ∈ A, ∑ y ∈ Y, w x y with hS₂
  -- the sums over the cells
  have h1 : ∑ i' ∈ Icc 1 i, ∑ x ∈ A, ∑ y ∈ Y, ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i' j x y * (r i' j - w x y) =
      S₁ - ∑ x ∈ A, ∑ y ∈ Y, Dle K Z.R P T i x y * w x y := by
    have h2 : ∀ i', ∑ x ∈ A, ∑ y ∈ Y, ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i' j x y * (r i' j - w x y) =
        ∑ j ∈ Icc 1 (Z.N K), r i' j * ∑ x ∈ A, ∑ y ∈ Y, Dij K Z.R P T i' j x y -
          ∑ x ∈ A, ∑ y ∈ Y, ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i' j x y * w x y := by
      intro i'
      simp only [mul_sub, sum_sub_distrib]
      congr 1
      simp only [mul_sum]
      rw [sum_comm (s := Icc 1 (Z.N K))]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => mul_comm _ _
    simp only [h2, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_Dij hB Z i x y, sum_mul]
    exact sum_congr rfl fun i' _ => (sum_mul _ _ _).symm
  have h3 : ∑ x ∈ A, ∑ y ∈ Y, Dle K Z.R P T i x y * w x y ≤ K.C₀ * S₂ := by
    rw [hS₂, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (Dle_le hB _ _ _ _) (hw x y)
  have h4 : ∀ i' ∈ Icc 1 i, -E₀ + K.βn n * ∑ x ∈ A, ∑ y ∈ Y, ∑ j ∈ Icc 1 (Z.N K),
      Dij K Z.R P T i' j x y * (r i' j - w x y) ≤ ∑ x ∈ A, FC K Z P T x Y i' := by
    intro i' hi'
    have h5 := hE i' (mem_Icc.2 ⟨(mem_Icc.1 hi').1, (mem_Icc.1 hi').2.trans hi⟩)
    refine (add_le_add_left h5 _).trans ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => FC_lower hB x Y i' (m x) (r i') (w x) ?_
    intro t ht y hy h6 h7
    have := hm x hx t ht y hy h6
    rwa [h7] at this
  have h5 := sum_le_sum h4
  rw [sum_add_distrib, ← mul_sum, h1, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h5
  have h6 : 0 ≤ S₁ := sum_nonneg fun i' _ => sum_nonneg fun j _ => mul_nonneg (hr _ _)
    (sum_nonneg fun x _ => sum_nonneg fun y _ => Dij_nonneg _ _ _ _ _ _ _ _)
  have h7 : 0 ≤ S₂ := sum_nonneg fun x _ => sum_nonneg fun y _ => hw _ _
  have h8 : (i : ℝ) * E₀ ≤ Z.N K * E₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hE₀
  have h9 : K.β * S₁ ≤ K.βn n * S₁ := mul_le_mul_of_nonneg_right hb1 h6
  have h10 : K.βn n * ∑ x ∈ A, ∑ y ∈ Y, Dle K Z.R P T i x y * w x y ≤ 4 * K.β * (K.C₀ * S₂) :=
    mul_le_mul hb2 h3 (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (Dle_nonneg _ _ _ _ _ _ _) (hw _ _))
      (by positivity)
  rw [mul_sub] at h5
  linarith

/-- The balance `Δ^F` of a vertex, added over the cells of the partners. -/
theorem sum_DelF (hB : Basic K P T) {s : ℕ} (hs : s ≤ T) (x : Fin n) (Y : Finset (Fin n)) (i : ℕ) :
    n * ∑ j ∈ Icc 1 (Z.N K), DelF K Z.R P s Y x i j = ∑ t ∈ range s, ∑ y ∈ Y,
      if s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i then 1 - K.βn n * gs K P t * (1 - St K P t x y) else 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast x.pos.ne'
  unfold DelF
  rw [← sum_div, mul_div_cancel₀ _ hn, sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hc := cl_mem hB Z ((mem_range.1 ht).le.trans hs) y
  by_cases h : s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i
  · rw [ite_eq_left h, sum_eq_single_of_mem _ hc]
    · rw [ite_eq_left ⟨h.1, h.2, rfl⟩]
    · intro j _ hj
      exact ite_eq_right fun h' => hj h'.2.2.symm
  · rw [ite_eq_right h]
    exact sum_eq_zero fun j _ => ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩

end TriangleGame.SysForAux
