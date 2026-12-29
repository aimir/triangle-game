module

public import TriangleGame.Board.SysForRows

/-!
# (S5), and the numbers `Z` in terms of the table

The errors of (S3) and (S4) are added up. `g` is the quality of the classes at time `T`, and `θ` bounds the numbers
`ξ`, `ν^{1/4}`, `ε` and `1/n`. The result is `A₁/R + A₂ g + A₃ θ`, where `A₂` depends on the number `N` of the cells and
`A₃` on `N` and the number `M` of the classes.
-/

@[expose] public section

open Finset

namespace TriangleGame.SysForAux

/-! ### The constants -/

noncomputable def A₁ (K : Cst) (C : ℝ) : ℝ :=
  4 * K.β * (K.C₀ * (C + K.C₀ + 1)) + K.β * (K.C₀ ^ 2 * (144 * K.β + 3)) + (C + K.C₀ + 1)

noncomputable def A₂ (K : Cst) (C N : ℝ) : ℝ :=
  4 * K.β * (K.C₀ * (N * (N * (16 * (K.C₀ + 1)) + 4)) + N * (N * (8 * (K.C₀ + 1))) + K.C₀ ^ 2) +
    N * (C + K.β * ((N + 1) * (8 * (K.C₀ + 1)))) + (N * (N * (16 * (K.C₀ + 1)) + 4) + N * 4)

noncomputable def A₃ (K : Cst) (C N M : ℝ) : ℝ :=
  4 * K.β * (K.C₀ * (3 + C) + K.C₀ ^ 2) + N * eB K + M ^ 2 * N * (N + C + 6) + (3 + C)

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T s0 : ℕ} {x₀ : Fin n} {C ε g θ : ℝ}

/-- The smallness of the parameters. -/
structure Smalls (K : Cst) (Z : Str) (n : ℕ) (ε θ : ℝ) : Prop where
  ε_nonneg : 0 ≤ ε
  ξ : Z.ξ ≤ θ
  ν : Z.ν ^ (1 / 4 : ℝ) ≤ θ
  ε : ε ≤ θ
  n : 1 / (n : ℝ) ≤ θ

theorem Smalls.ν' (h : Smalls K Z n ε θ) : Z.ν ≤ θ := by
  refine le_trans ?_ h.ν
  calc Z.ν = Z.ν ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge Z.ν_pos Z.ν_le (by norm_num)

theorem Smalls.θ_nonneg (h : Smalls K Z n ε θ) : 0 ≤ θ := h.ε_nonneg.trans h.ε

/-! ### The errors in total -/

section Totals

variable {M : ℕ} {f : Fin n → Fin M}

theorem wA_tot (hB : Basic K P T) (h : Near f K Z P T g) :
    Tot f (wA f K Z P T) (Z.N K * (Z.N K * (16 * (K.C₀ + 1) * g) + 4 * g)) := by
  have h1 := Tot.sum (Icc 1 (Z.N K)) fun i hi =>
    (Tot.sum (Icc 1 (Z.N K)) fun j hj => dS_tot hB h hi hj).add (dL_tot h (mem_Icc.1 hi).2)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
  exact h1

theorem ddO_tot {e : Fin n → ℝ} {d : Fin n → Fin n → ℝ} {c : ℝ} (he : ∑ y, e y ≤ c * n)
    (hd : ∑ x, ∑ y, d x y ≤ c * n ^ 2) : Tot f (ddO e d) c := ⟨fun _ => he, hd⟩

theorem ΔO_tot (hg : 0 ≤ g) (ho : ∑ y, om P s0 T y ≤ g * n) :
    Tot f (fun a _ y => K.C₀ / n * ∑ k, ΔO (f := f) K P s0 T a k y) (K.C₀ ^ 2 * g) := by
  constructor
  · intro x
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast x.pos.ne'
    have h1 : ∀ y, K.C₀ / n * ∑ k, ΔO (f := f) K P s0 T none k y = K.C₀ ^ 2 * om P s0 T y := by
      intro y
      simp only [ΔO, om]
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
      field_simp
    simp only [h1]
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left ho (sq_nonneg _)
  · simp only [ΔO, sum_const_zero, mul_zero]
    positivity

/-- The bound for the errors in (S3) that belong to pairs. -/
noncomputable def t₃ (K : Cst) (C R N g θ : ℝ) : ℝ :=
  4 * K.β * (K.C₀ * ((C + K.C₀ + 1) / R + θ + (2 + C) * θ + N * (N * (16 * (K.C₀ + 1) * g) + 4 * g)) +
    (N * (N * (8 * (K.C₀ + 1) * g)) + K.C₀ ^ 2 * θ + K.C₀ ^ 2 * g))

theorem w₃_tot (hB : Basic K P T) (h : Near f K Z P T g) (hS : Smalls K Z n ε θ)
    {e : Fin n → ℝ} {d : Fin n → Fin n → ℝ} (he : ∑ y, e y ≤ (2 + C) * θ * n)
    (hd : ∑ x, ∑ y, d x y ≤ (2 + C) * θ * n ^ 2) (ho : ∑ y, om P s0 T y ≤ g * n) :
    Tot f (w₃ f K Z P T C ε (ddO e d) (ΔO K P s0 T)) (t₃ K C Z.R (Z.N K) g θ) := by
  have hc := C₀_pos K
  have hβ := β_pos' K
  have h1 := (((Tot.const (f := f) (c₀ K Z C ε)).add (ddO_tot he hd)).add (wA_tot hB h)).mul hc.le
  have h2 := Tot.sum (Icc 1 (Z.N K)) fun i hi => dU_tot hB h hi
  have h3 := (Tot.diag (f := f)).mul (sq_nonneg K.C₀)
  have h4 := (h1.add ((h2.add h3).add (ΔO_tot (f := f) (K := K) h.nonneg ho))).mul (b := 4 * K.β) (by positivity)
  refine Tot.mono h4 ?_
  unfold t₃ c₀
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  have := hS.ε
  have := hS.n
  gcongr

/-- The bound for the errors in (S4) that belong to pairs. -/
noncomputable def t₄ (K : Cst) (N g θ : ℝ) : ℝ := eB K * θ + K.β * ((N + 1) * (8 * (K.C₀ + 1) * g))

theorem w₄_tot (hB : Basic K P T) (h : Near f K Z P T g) (hS : Smalls K Z n ε θ) {i : ℕ} (hi : i ≤ Z.N K) :
    Tot f (w₄ f K Z P T i) (t₄ K (Z.N K) g θ) := by
  have hβ := β_pos' K
  have he : 0 ≤ eB K := (Real.exp_pos _).le
  have h1 := Tot.sum (range (Z.N K + 1)) fun j hj => dQ_tot hB h hi (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have h2 := ((Tot.diag (f := f)).mul he).add (h1.mul hβ.le)
  refine Tot.mono h2 ?_
  unfold t₄
  rw [card_range]
  have := hS.n
  push_cast
  gcongr

theorem card_Kp_le (f : Fin n → Fin M) : (Fintype.card (Kp f) : ℝ) ≤ M := by
  have h := Fintype.card_subtype_le fun J : Fin M => ∃ x, f x = J
  rw [Fintype.card_fin] at h
  exact_mod_cast h

end Totals

/-! ### The table is a system -/

section Table

/-- The errors in (S3). -/
noncomputable def eT (x₀ : Fin n) (K : Cst) (Z : Str) (P : Course (Pr n)) (T s0 : ℕ) (C ε : ℝ) (e : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (a : Option (Kp (cls K Z P s0))) (B : Kp (cls K Z P s0)) : ℝ :=
  errOf (cls K Z P s0) x₀ (fun a _ => Z.N K * E₀O K Z C ε a + Z.N K * E₁O Z ε a)
    (w₃ (cls K Z P s0) K Z P T C ε (ddO e d) (ΔO K P s0 T)) a B

/-- The errors in (S4) that are small also after a summation over the cells. -/
noncomputable def eS (x₀ : Fin n) (K : Cst) (Z : Str) (P : Course (Pr n)) (T s0 : ℕ) (C ε : ℝ)
    (a : Option (Kp (cls K Z P s0))) (i : ℕ) (B : Kp (cls K Z P s0)) : ℝ :=
  errOf (cls K Z P s0) x₀ (E₄O x₀ Z P s0 T C ε) (w₄ (cls K Z P s0) K Z P T i) a B

/-- The other errors in (S4). -/
noncomputable def eO (x₀ : Fin n) (K : Cst) (Z : Str) (P : Course (Pr n)) (T s0 : ℕ)
    (a : Option (Kp (cls K Z P s0))) (i : ℕ) (B : Kp (cls K Z P s0)) : ℝ :=
  errOf (cls K Z P s0) x₀ (fun _ _ => 0) (fun _ x y => K.β * omw K Z P T i x y) a B

/-- The bounds `ê`. -/
noncomputable def ehT (x₀ : Fin n) (K : Cst) (Z : Str) (P : Course (Pr n)) (T s0 : ℕ) (C ε : ℝ) (e : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (a : Option (Kp (cls K Z P s0))) : ℝ :=
  ∑ B, ms (cls K Z P s0) B * eT x₀ K Z P T s0 C ε e d a B + K.β * (K.C₀ ^ 2 * (144 * K.β + 3) / Z.R) +
    ∑ i ∈ Icc 1 (Z.N K), ∑ B, ms (cls K Z P s0) B * eS x₀ K Z P T s0 C ε a i B

variable {e : Fin n → ℝ} {d : Fin n → Fin n → ℝ}

theorem one_le_M (Z : Str) : (1 : ℝ) ≤ Z.M := by exact_mod_cast Z.M_pos

theorem E₀O_nonneg {M : ℕ} {f : Fin n → Fin M} (hC : 0 ≤ C) (hε : 0 ≤ ε) (a : Option (Kp f)) : 0 ≤ E₀O K Z C ε a := by
  have := Z.ξ_pos; have := Z.ν_pos
  cases a <;> simp only [E₀O] <;> positivity

theorem E₁O_nonneg {M : ℕ} {f : Fin n → Fin M} (hε : 0 ≤ ε) (a : Option (Kp f)) : 0 ≤ E₁O Z ε a := by
  have := Z.ξ_pos
  cases a <;> simp only [E₁O] <;> positivity

/-- What is left after the errors have been added up. -/
theorem sum_const_le (hC : 0 ≤ C) (hg : 0 ≤ g) (hθ : 0 ≤ θ) {N M : ℝ} (hN : 0 ≤ N) {X : ℝ}
    (hX : X ≤ M ^ 2 * N * (N + C + 6) * θ + N * (C * g)) :
    X + t₃ K C Z.R N g θ + K.β * (K.C₀ ^ 2 * (144 * K.β + 3) / Z.R) + N * t₄ K N g θ ≤
      A₁ K C / Z.R + A₂ K C N * g + A₃ K C N M * θ := by
  have hc := C₀_pos K
  have hR := R_pos' Z
  have h1 : 0 ≤ (C + K.C₀ + 1) / Z.R := by positivity
  have h2 : 0 ≤ (N * (N * (16 * (K.C₀ + 1)) + 4) + N * 4) * g := by positivity
  have h3 : 0 ≤ (3 + C) * θ := by positivity
  have e1 : A₁ K C / Z.R + A₂ K C N * g + A₃ K C N M * θ =
      (M ^ 2 * N * (N + C + 6) * θ + N * (C * g)) + t₃ K C Z.R N g θ +
        K.β * (K.C₀ ^ 2 * (144 * K.β + 3) / Z.R) + N * t₄ K N g θ +
        ((C + K.C₀ + 1) / Z.R + (N * (N * (16 * (K.C₀ + 1)) + 4) + N * 4) * g + (3 + C) * θ) := by
    unfold A₁ A₂ A₃ t₃ t₄
    field_simp
    ring
  rw [e1]
  linarith

theorem ehT_star (hB : Basic K P T) (hS : Smalls K Z n ε θ) (hC : 0 ≤ C) (h : Near (cls K Z P s0) K Z P T g)
    (he : ∑ y, e y ≤ (2 + C) * θ * n) (hd : ∑ x, ∑ y, d x y ≤ (2 + C) * θ * n ^ 2)
    (ho : ∑ y, om P s0 T y ≤ g * n) :
    ehT x₀ K Z P T s0 C ε e d none ≤ A₁ K C / Z.R + A₂ K C (Z.N K) * g + A₃ K C (Z.N K) Z.M * θ := by
  have hθ := hS.θ_nonneg
  have hg := h.nonneg
  have hM := one_le_M Z
  have hN : (1 : ℝ) ≤ Z.N K := by exact_mod_cast one_le_N K Z
  have hκ := card_Kp_le (cls K Z P s0)
  have hn : (0 : ℝ) < n := by exact_mod_cast x₀.pos
  have h1 : ∑ B, ms (cls K Z P s0) B * eT x₀ K Z P T s0 C ε e d none B ≤
      Z.M * (Z.N K * ((Z.N K + C + 1) * θ) + Z.N K * (2 * θ)) + t₃ K C Z.R (Z.N K) g θ := by
    refine errOf_star ?_ (w₃_tot hB h hS he hd ho)
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [E₀O, E₁O]
    have h2 : (Z.N K * Z.ξ + C * Z.ν ^ (1 / 4 : ℝ) + ε) * n ≤ (Z.N K + C + 1) * θ * n := by
      have := hS.ξ; have := hS.ν; have := hS.ε
      have h3 : Z.N K * Z.ξ ≤ Z.N K * θ := by gcongr
      have h4 : C * Z.ν ^ (1 / 4 : ℝ) ≤ C * θ := by gcongr
      gcongr; linarith
    have h3 : (Z.ξ + ε) * n ≤ 2 * θ * n := by
      have := hS.ξ; have := hS.ε
      gcongr; linarith
    calc (Fintype.card (Kp (cls K Z P s0)) : ℝ) * (Z.N K * ((Z.N K * Z.ξ + C * Z.ν ^ (1 / 4 : ℝ) + ε) * n) +
          Z.N K * ((Z.ξ + ε) * n))
        ≤ Fintype.card (Kp (cls K Z P s0)) * (Z.N K * ((Z.N K + C + 1) * θ * n) + Z.N K * (2 * θ * n)) := by gcongr
      _ ≤ Z.M * (Z.N K * ((Z.N K + C + 1) * θ * n) + Z.N K * (2 * θ * n)) :=
          mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = _ := by ring
  have h2 : ∀ i ∈ Icc 1 (Z.N K), ∑ B, ms (cls K Z P s0) B * eS x₀ K Z P T s0 C ε none i B ≤
      Z.M * (2 * θ) + C * g + t₄ K (Z.N K) g θ := by
    intro i hi
    refine errOf_star ?_ (w₄_tot hB h hS (mem_Icc.1 hi).2)
    simp only [E₄O, sum_add_distrib, ← mul_sum, sum_row (cls K Z P s0) x₀ fun y => om P s0 T y]
    rw [sum_const, card_univ, nsmul_eq_mul]
    have h3 : (Z.ξ + ε) * n ≤ 2 * θ * n := by
      have := hS.ξ; have := hS.ε
      gcongr; linarith
    have h4 : ∑ y, om P s0 T y ≤ g * n := ho
    calc _ = (Fintype.card (Kp (cls K Z P s0)) : ℝ) * ((Z.ξ + ε) * n) + C * ∑ y, om P s0 T y := by ring
      _ ≤ Fintype.card (Kp (cls K Z P s0)) * (2 * θ * n) + C * (g * n) := by gcongr
      _ ≤ Z.M * (2 * θ * n) + C * (g * n) :=
          add_le_add_left (mul_le_mul_of_nonneg_right hκ (by positivity)) _
      _ = _ := by ring
  have h3 := sum_le_sum h2
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h3
  refine le_trans ?_ (sum_const_le (K := K) (Z := Z) (N := Z.N K) (M := Z.M)
    (X := Z.M * (Z.N K * ((Z.N K + C + 1) * θ) + Z.N K * (2 * θ)) + Z.N K * (Z.M * (2 * θ) + C * g))
    hC hg hθ (by linarith) ?_)
  · unfold ehT
    linarith
  · have h4 : (Z.M : ℝ) * (Z.N K * (Z.N K + C + 5) * θ) ≤ Z.M ^ 2 * (Z.N K * (Z.N K + C + 6) * θ) := by
      have h5 : (Z.M : ℝ) ≤ Z.M ^ 2 := by nlinarith
      gcongr; norm_num
    linarith

theorem ehT_cls (x₀ : Fin n) (hB : Basic K P T) (hS : Smalls K Z n ε θ) (hC : 0 ≤ C) (h : Near (cls K Z P s0) K Z P T g)
    (he : ∑ y, e y ≤ (2 + C) * θ * n) (hd : ∑ x, ∑ y, d x y ≤ (2 + C) * θ * n ^ 2)
    (ho : ∑ y, om P s0 T y ≤ g * n) :
    ∑ A, ms (cls K Z P s0) A * ehT x₀ K Z P T s0 C ε e d (some A) ≤
      A₁ K C / Z.R + A₂ K C (Z.N K) * g + A₃ K C (Z.N K) Z.M * θ := by
  have hθ := hS.θ_nonneg
  have hg := h.nonneg
  have hM := one_le_M Z
  have hN : (1 : ℝ) ≤ Z.N K := by exact_mod_cast one_le_N K Z
  have hκ := card_Kp_le (cls K Z P s0)
  have hn : (0 : ℝ) < n := by exact_mod_cast x₀.pos
  have hκ2 : (Fintype.card (Kp (cls K Z P s0)) : ℝ) * Fintype.card (Kp (cls K Z P s0)) ≤ Z.M ^ 2 := by
    rw [sq]; gcongr
  have h1 : ∑ A, ms (cls K Z P s0) A * ∑ B, ms (cls K Z P s0) B * eT x₀ K Z P T s0 C ε e d (some A) B ≤
      Z.M ^ 2 * (Z.N K * (Z.N K * θ) + Z.N K * θ) + t₃ K C Z.R (Z.N K) g θ := by
    refine errOf_cls x₀ ?_ (w₃_tot hB h hS he hd ho)
    simp only [E₀O, E₁O, sum_const, card_univ, nsmul_eq_mul]
    have := hS.ε; have := hS.ε_nonneg
    calc (Fintype.card (Kp (cls K Z P s0)) : ℝ) * (Fintype.card (Kp (cls K Z P s0)) *
          (Z.N K * (Z.N K * ε * n ^ 2) + Z.N K * (ε * n ^ 2)))
        = Fintype.card (Kp (cls K Z P s0)) * Fintype.card (Kp (cls K Z P s0)) *
          ((Z.N K * (Z.N K * ε) + Z.N K * ε) * n ^ 2) := by ring
      _ ≤ Z.M ^ 2 * ((Z.N K * (Z.N K * θ) + Z.N K * θ) * n ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : ∀ i ∈ Icc 1 (Z.N K), ∑ A, ms (cls K Z P s0) A * ∑ B, ms (cls K Z P s0) B *
      eS x₀ K Z P T s0 C ε (some A) i B ≤ Z.M ^ 2 * θ + t₄ K (Z.N K) g θ := by
    intro i hi
    refine errOf_cls x₀ ?_ (w₄_tot hB h hS (mem_Icc.1 hi).2)
    simp only [E₄O, sum_const, card_univ, nsmul_eq_mul]
    have := hS.ε; have := hS.ε_nonneg
    calc (Fintype.card (Kp (cls K Z P s0)) : ℝ) * (Fintype.card (Kp (cls K Z P s0)) * (ε * n ^ 2))
        = Fintype.card (Kp (cls K Z P s0)) * Fintype.card (Kp (cls K Z P s0)) * (ε * n ^ 2) := by ring
      _ ≤ Z.M ^ 2 * (θ * n ^ 2) := by gcongr
      _ = _ := by ring
  have h3 := sum_le_sum h2
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h3
  have h4 : ∑ A, ms (cls K Z P s0) A * ehT x₀ K Z P T s0 C ε e d (some A) =
      ∑ A, ms (cls K Z P s0) A * ∑ B, ms (cls K Z P s0) B * eT x₀ K Z P T s0 C ε e d (some A) B +
      K.β * (K.C₀ ^ 2 * (144 * K.β + 3) / Z.R) +
      ∑ i ∈ Icc 1 (Z.N K), ∑ A, ms (cls K Z P s0) A * ∑ B, ms (cls K Z P s0) B *
        eS x₀ K Z P T s0 C ε (some A) i B := by
    unfold ehT
    simp only [mul_add, sum_add_distrib]
    rw [← sum_mul, sum_ms_one _ x₀.pos, one_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun A _ => mul_sum _ _ _
  rw [h4]
  refine le_trans ?_ (sum_const_le (K := K) (Z := Z) (N := Z.N K) (M := Z.M)
    (X := Z.M ^ 2 * (Z.N K * (Z.N K * θ) + Z.N K * θ) + Z.N K * (Z.M ^ 2 * θ))
    hC hg hθ (by linarith) ?_)
  · linarith
  · have h5 : 0 ≤ (Z.M : ℝ) ^ 2 * Z.N K * (C + 4) * θ := by positivity
    have h6 : 0 ≤ (Z.N K : ℝ) * (C * g) := by positivity
    linarith

/-- The table of the averages is a system. -/
theorem tab_ok (hB : Basic K P T) (hs : s0 ≤ T) (hL : LargeR K Z n) (hb1 : K.β ≤ K.βn n) (hb2 : K.βn n ≤ 4 * K.β)
    (hτ : TauNear (cls K Z P s0) K Z P T) (hS : Smalls K Z n ε θ) (hC : 0 ≤ C) (h : Near (cls K Z P s0) K Z P T g)
    (hlev : LevOk K ε P T) (hbulk : BulkOk K Z.R ε P T) (hpair : PairOk K ε P T)
    (hd0 : ∀ x y, 0 ≤ d x y) (hd : ∑ x, ∑ y, d x y ≤ (2 + C) * θ * n ^ 2)
    (hdS : ∀ x y, ∀ t ≤ T, s(x, y) ∈ op P t →
      |St K P t x y - Sci K Z.R P T x y (cl K Z.R P t x) (cl K Z.R P t y)| ≤ C / Z.R + d x y)
    (hc : Clean K Z P s0 x₀) (hl : LastOk K Z C ε P T s0 x₀) (he0 : ∀ y, 0 ≤ e y) (he : ∑ y, e y ≤ (2 + C) * θ * n)
    (heS : ∀ y, ∀ t ≤ T, s(x₀, y) ∈ op P t →
      St K P t x₀ y ≤ Sci K Z.R P T x₀ y (cl K Z.R P t x₀) (cl K Z.R P t y) + C / Z.R + e y ∧
      (s0 ≤ t → Sfr K P s0 t x₀ y ≤ Sci K Z.R P T x₀ y (cl K Z.R P t x₀) (cl K Z.R P t y) + C / Z.R + e y))
    (ho : ∑ y, om P s0 T y ≤ g * n) {μ : ℝ}
    (hμ : A₁ K C / Z.R + A₂ K C (Z.N K) * g + A₃ K C (Z.N K) Z.M * θ ≤ μ) :
    (tab (cls K Z P s0) x₀ K Z P T (eT x₀ K Z P T s0 C ε e d)
      (fun a i B => eS x₀ K Z P T s0 C ε a i B + eO x₀ K Z P T s0 a i B) (ehT x₀ K Z P T s0 C ε e d)).Ok
      K.β K.C₀ K.η K.hb μ := by
  have hε := hS.ε_nonneg
  have hR := R_pos' Z
  have hβ := β_pos' K
  have hC₀ := C₀_pos K
  have hrow : ∀ a, RowIn (cls K Z P s0) x₀ K Z P T C (ddO e d) (ΔO K P s0 T) (E₀O K Z C ε) (E₁O Z ε) a := by
    intro a
    cases a with
    | none => exact rowIn_none hB hs hC hε hc hl he0 heS
    | some A => exact rowIn_some hB hbulk hε hd0 hdS A
  have hw : ∀ a (B : Kp (cls K Z P s0)) i, ∑ x ∈ row (cls K Z P s0) x₀ a,
      ∑ y ∈ row (cls K Z P s0) x₀ (some B) ∩ Ot P (tauN K Z.R P T x i) x, Wt K P (tauN K Z.R P T x i) x y ≤
      (row (cls K Z P s0) x₀ a).card * (row (cls K Z P s0) x₀ (some B)).card + E₄O x₀ Z P s0 T C ε a B := by
    intro a B i
    cases a with
    | none => exact weight_none hl B i
    | some A => exact weight_some hpair A B i
  have hw₃ : ∀ a x y, 0 ≤ w₃ (cls K Z P s0) K Z P T C ε (ddO e d) (ΔO K P s0 T) a x y := by
    intro a x y
    have h1 : 0 ≤ c₀ K Z C ε := by unfold c₀; positivity
    have h2 := (hrow a).dd_nonneg x y
    have h3 := wA_nonneg (f := cls K Z P s0) (K := K) (Z := Z) (P := P) (T := T) a x y
    have h4 : 0 ≤ ∑ i ∈ Icc 1 (Z.N K), dU (cls K Z P s0) K Z P T i a x y := sum_nonneg fun i _ => dU_nonneg _ _ _ _
    have h5 : 0 ≤ ∑ k, ΔO K P s0 T a k y := sum_nonneg fun k _ => (hrow a).Δ_nonneg k y
    have h6 : (0 : ℝ) ≤ if x = y then 1 else 0 := by split_ifs <;> norm_num
    unfold w₃
    positivity
  have hw₄ : ∀ i a x y, 0 ≤ w₄ (cls K Z P s0) K Z P T i a x y := by
    intro i a x y
    have h1 : 0 ≤ eB K := (Real.exp_pos _).le
    have h4 : 0 ≤ ∑ j ∈ range (Z.N K + 1), dQ (cls K Z P s0) K Z P T i j a x y := sum_nonneg fun i _ => dQ_nonneg _ _ _ _ _
    have h6 : (0 : ℝ) ≤ if x = y then 1 else 0 := by split_ifs <;> norm_num
    unfold w₄
    positivity
  have heT : ∀ a B, 0 ≤ eT x₀ K Z P T s0 C ε e d a B := fun a B => errOf_nonneg
    (fun a _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (E₀O_nonneg hC hε a))
      (mul_nonneg (Nat.cast_nonneg _) (E₁O_nonneg hε a))) hw₃ a B
  have heS' : ∀ a i B, 0 ≤ eS x₀ K Z P T s0 C ε a i B := fun a i B => errOf_nonneg (E₄O_nonneg hC hε) (hw₄ i) a B
  have heO : ∀ a i B, 0 ≤ eO x₀ K Z P T s0 a i B := fun a i B => errOf_nonneg (fun _ _ => le_rfl)
    (fun _ x y => mul_nonneg hβ.le (omw_nonneg _ _ _ _ _ _ _)) a B
  have hms : ∀ B, 0 < ms (cls K Z P s0) B := ms_pos (cls K Z P s0) x₀
  have heO' : ∀ a i, ∑ B, ms (cls K Z P s0) B * eO x₀ K Z P T s0 a i B ≤ K.β * (K.C₀ ^ 2 * (144 * K.β + 3) / Z.R) := by
    intro a i
    refine errOf_row (fun _ _ => rfl) (fun a x => ?_) a
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_omw_le hB hb2 hL i x) hβ.le
  constructor
  case R_pos => exact hR
  case m_pos => exact hms
  case sum_m => exact sum_ms_one _ x₀.pos
  case D_nonneg => exact tab_D_nonneg
  case H_nonneg => exact tab_H_nonneg
  case H_le_one => exact tab_H_le
  case H_zero => exact tab_H_zero
  case τ_zero => exact tab_τ_zero
  case D_le => exact fun a B => tab_D_le hB a B _
  case H_anti => exact tab_H_anti
  case D_cell => exact fun a i _ => tab_D_cell hB hL a i
  case H_cell => exact fun a i _ => tab_H_cell hB hL a i
  case τ_mono => exact fun a i _ => tab_τ_mono a i
  case τ_step => exact fun a i hi => tab_τ_step hB hL a (mem_Icc.1 hi).1
  case compat => exact fun a B i _ j _ hD => tab_compat_of_pos hB hτ hD
  case s3 => exact fun a B i hi => tab_s3 hB hL hlev hb1 hb2 hC hε (hrow a) B hi
  case s4 => exact fun a B i hi j hj hij => tab_s4 hB hτ hb1 hb2 (E₄O_nonneg hC hε a B) hi (hw a B i) hj hij
  case e_nonneg => exact heT
  case e'_nonneg => exact fun a i B => add_nonneg (heS' a i B) (heO a i B)
  case e_le =>
    intro a i hi
    replace hi : i ∈ Icc 1 (Z.N K) := hi
    change ∑ B, ms (cls K Z P s0) B * eT x₀ K Z P T s0 C ε e d a B +
      ∑ B, ms (cls K Z P s0) B * (eS x₀ K Z P T s0 C ε a i B + eO x₀ K Z P T s0 a i B) ≤ ehT x₀ K Z P T s0 C ε e d a
    simp only [mul_add, sum_add_distrib]
    have h1 := single_le_sum (f := fun i => ∑ B, ms (cls K Z P s0) B * eS x₀ K Z P T s0 C ε a i B)
      (fun i _ => sum_nonneg fun B _ => mul_nonneg (hms B).le (heS' a i B)) hi
    have h2 := heO' a i
    unfold ehT
    linarith
  case ehat_nonneg =>
    intro a
    change 0 ≤ ehT x₀ K Z P T s0 C ε e d a
    have h1 : 0 ≤ ∑ B, ms (cls K Z P s0) B * eT x₀ K Z P T s0 C ε e d a B :=
      sum_nonneg fun B _ => mul_nonneg (hms B).le (heT a B)
    have h2 : 0 ≤ ∑ i ∈ Icc 1 (Z.N K), ∑ B, ms (cls K Z P s0) B * eS x₀ K Z P T s0 C ε a i B :=
      sum_nonneg fun i _ => sum_nonneg fun B _ => mul_nonneg (hms B).le (heS' a i B)
    unfold ehT
    positivity
  case ehat_star => exact (ehT_star hB hS hC h he hd ho).trans hμ
  case ehat_sum => exact (ehT_cls x₀ hB hS hC h he hd ho).trans hμ

/-! ### The numbers `Z` for the partners of `x₀` -/

/-- The error of the partner `y` in the last part of `SysFor`. -/
noncomputable def dT (x₀ : Fin n) (K : Cst) (Z : Str) (P : Course (Pr n)) (T s0 : ℕ) (e : Fin n → ℝ) (y : Fin n) : ℝ :=
  e y + wA (cls K Z P s0) K Z P T none x₀ y +
    ∑ j ∈ Icc 1 (Z.N K), dL (cls K Z P s0) K Z P T j (some (Jc (cls K Z P s0) y)) y y

theorem dT_nonneg (he0 : ∀ y, 0 ≤ e y) (y : Fin n) : 0 ≤ dT x₀ K Z P T s0 e y :=
  add_nonneg (add_nonneg (he0 y) (wA_nonneg _ _ _)) (sum_nonneg fun _ _ => dL_nonneg _ _ _ _)

theorem last_const_le (hC : 0 ≤ C) (hg : 0 ≤ g) (hθ : 0 ≤ θ) :
    (C + K.C₀ + 1) / Z.R + (Z.N K * (Z.N K * (16 * (K.C₀ + 1)) + 4) + Z.N K * 4) * g + (3 + C) * θ ≤
      A₁ K C / Z.R + A₂ K C (Z.N K) * g + A₃ K C (Z.N K) Z.M * θ := by
  have hc := C₀_pos K
  have hβ := β_pos' K
  have hR := R_pos' Z
  have he : 0 ≤ eB K := (Real.exp_pos _).le
  unfold A₁ A₂ A₃
  gcongr ?_ / _ + ?_ * _ + ?_ * _
  · exact le_add_of_nonneg_left (by positivity)
  · exact le_add_of_nonneg_left (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

theorem sum_dT_le (hB : Basic K P T) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (h : Near (cls K Z P s0) K Z P T g)
    (he : ∑ y, e y ≤ (2 + C) * θ * n) {μ : ℝ}
    (hμ : A₁ K C / Z.R + A₂ K C (Z.N K) * g + A₃ K C (Z.N K) Z.M * θ ≤ μ) :
    ∑ y, dT x₀ K Z P T s0 e y ≤ μ * n := by
  have hc := C₀_pos K
  have hR := R_pos' Z
  have hn : (0 : ℝ) < n := by exact_mod_cast x₀.pos
  have h1 := (wA_tot hB h).star x₀
  have h2 : ∀ j ∈ Icc 1 (Z.N K), ∑ y, dL (cls K Z P s0) K Z P T j (some (Jc (cls K Z P s0) y)) y y ≤ 4 * g * n := by
    intro j hj
    have h3 := (dL_tot h (mem_Icc.1 hj).2).cls
    have h4 : ∀ x, ∑ y, dL (cls K Z P s0) K Z P T j (some (Jc (cls K Z P s0) x)) x y =
        n * dL (cls K Z P s0) K Z P T j (some (Jc (cls K Z P s0) x)) x x := by
      intro x
      simp only [dL, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [h4] at h3
    rw [← mul_sum] at h3
    refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hn
    ring
  have h3 := sum_le_sum h2
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, sum_comm] at h3
  unfold dT
  rw [sum_add_distrib, sum_add_distrib]
  have h4 := mul_le_mul_of_nonneg_right ((last_const_le (K := K) (Z := Z) hC h.nonneg hθ).trans hμ) hn.le
  have h5 : 0 ≤ (C + K.C₀ + 1) / Z.R * n := by positivity
  have h6 : 0 ≤ θ * n := by positivity
  linarith

theorem Zt_le (hB : Basic K P T) (hL : LargeR K Z n) (hlev : LevOk K ε P T) (hS : Smalls K Z n ε θ) (hC : 0 ≤ C)
    (hg : 0 ≤ g) {μ : ℝ}
    (hμ : A₁ K C / Z.R + A₂ K C (Z.N K) * g + A₃ K C (Z.N K) Z.M * θ ≤ μ)
    {e₁ : Option (Kp (cls K Z P s0)) → Kp (cls K Z P s0) → ℝ}
    {e₂ : Option (Kp (cls K Z P s0)) → ℕ → Kp (cls K Z P s0) → ℝ} {eh : Option (Kp (cls K Z P s0)) → ℝ}
    {y : Fin n} {t : ℕ} (ht : t ≤ T)
    (heS : St K P t x₀ y ≤ Sci K Z.R P T x₀ y (cl K Z.R P t x₀) (cl K Z.R P t y) + C / Z.R + e y) :
    Zt K P t x₀ y ≤
      (tab (cls K Z P s0) x₀ K Z P T e₁ e₂ eh).S none (Jc (cls K Z P s0) y) (cl K Z.R P t x₀) (cl K Z.R P t y) +
        max (K.hb ((tab (cls K Z P s0) x₀ K Z P T e₁ e₂ eh).lam none (cl K Z.R P t x₀)))
          (K.hb ((tab (cls K Z P s0) x₀ K Z P T e₁ e₂ eh).lam (some (Jc (cls K Z P s0) y)) (cl K Z.R P t y))) +
        μ + dT x₀ K Z P T s0 e y := by
  have hc := C₀_pos K
  have hθ := hS.θ_nonneg
  have hx : x₀ ∈ row (cls K Z P s0) x₀ none := (mem_row_none _ _).2 rfl
  have h1 := (abs_le.1 (hb_near (x₀ := x₀) (e := e₁) (e' := e₂) (eh := eh) hB hL hlev hx ht y)).2
  have h2 := (abs_le.1 (hb_near (x₀ := x₀) (e := e₁) (e' := e₂) (eh := eh) hB hL hlev
    (mem_row_Jc (cls K Z P s0) x₀ y) ht y)).2
  have h3 := (abs_le.1 (le_refl (dS (cls K Z P s0) K Z P T (cl K Z.R P t x₀) (cl K Z.R P t y) none x₀ y))).2
  have h4 := wA_ge (P := P) (T := T) (f := cls K Z P s0) (cl_mem hB Z ht x₀) (cl_mem hB Z ht y) none x₀ y
  have h5 := single_le_sum (f := fun j => dL (cls K Z P s0) K Z P T j (some (Jc (cls K Z P s0) y)) y y)
    (fun j _ => dL_nonneg _ _ _ _) (cl_mem hB Z ht y)
  have h6 := dS_nonneg (f := cls K Z P s0) (K := K) (Z := Z) (P := P) (T := T) (cl K Z.R P t x₀) (cl K Z.R P t y) none x₀ y
  have h7 := dL_nonneg (f := cls K Z P s0) (K := K) (Z := Z) (P := P) (T := T) (cl K Z.R P t x₀) none x₀ y
  have h8 := dL_nonneg (f := cls K Z P s0) (K := K) (Z := Z) (P := P) (T := T) (cl K Z.R P t y)
    (some (Jc (cls K Z P s0) y)) y y
  have h9 := (last_const_le (K := K) (Z := Z) hC hg hθ).trans hμ
  have h10 : 0 ≤ (Z.N K * (Z.N K * (16 * (K.C₀ + 1)) + 4) + Z.N K * 4) * g := by positivity
  have h11 : (C + K.C₀ + 1) / Z.R = C / Z.R + (K.C₀ + 1) / Z.R := by ring
  have h12 : 0 ≤ (2 + C) * θ := by positivity
  have h13 := hS.ε
  have e1 : Zt K P t x₀ y = St K P t x₀ y + max (K.hb (lam K P t x₀)) (K.hb (lam K P t y)) := rfl
  rw [e1, tab_S hB hx]
  unfold Sr at h3
  unfold dT
  -- the two levels
  have h14 : max (K.hb (lam K P t x₀)) (K.hb (lam K P t y)) ≤
      max (K.hb ((tab (cls K Z P s0) x₀ K Z P T e₁ e₂ eh).lam none (cl K Z.R P t x₀)))
        (K.hb ((tab (cls K Z P s0) x₀ K Z P T e₁ e₂ eh).lam (some (Jc (cls K Z P s0) y)) (cl K Z.R P t y))) +
      ((K.C₀ + 1) / Z.R + ε + dL (cls K Z P s0) K Z P T (cl K Z.R P t x₀) none x₀ y +
        dL (cls K Z P s0) K Z P T (cl K Z.R P t y) (some (Jc (cls K Z P s0) y)) y y) := by
    refine max_le ?_ ?_
    · refine (sub_le_iff_le_add'.1 h1).trans (add_le_add (le_max_left _ _) ?_); linarith
    · refine (sub_le_iff_le_add'.1 h2).trans (add_le_add (le_max_right _ _) ?_); linarith
  linarith

end Table

end TriangleGame.SysForAux
