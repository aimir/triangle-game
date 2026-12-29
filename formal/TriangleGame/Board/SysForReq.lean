module

public import TriangleGame.Board.SysForHits
public import TriangleGame.Board.SysForExp

/-!
# (S3) and (S4) for the table of the averages, with explicit errors

The proofs are the same for the row of a class and for the row of the vertex `x₀`. What differs is collected in the
hypotheses `RowIn`: the number `m` that the balance of the free claims contains, the density `F` that the balance of
the hits contains, and the errors `E₀`, `E₁`, `E₄` of the balances.
-/

@[expose] public section

open Finset

namespace TriangleGame.SysForAux

variable {n M : ℕ} {f : Fin n → Fin M} {x₀ : Fin n} {K : Cst} {Z : Str} {P : Course (Pr n)} {T : ℕ}
  {e : Option (Kp f) → Kp f → ℝ} {e' : Option (Kp f) → ℕ → Kp f → ℝ} {eh : Option (Kp f) → ℝ} {C ε : ℝ}

/-! ### Levels and the numbers `ρ` -/

/-- The error that is the same for all pairs. -/
noncomputable def c₀ (K : Cst) (Z : Str) (C ε : ℝ) : ℝ := (C + K.C₀ + 1) / Z.R + ε

theorem lam_near (hB : Basic K P T) (hL : LargeR K Z n) (hlev : LevOk K ε P T) {t : ℕ} (ht : t ≤ T) (x : Fin n) :
    |lam K P t x - (∑ k, Dle K Z.R P T (cl K Z.R P t x) x k) / n| ≤ (K.C₀ + 1) / Z.R + ε := by
  have hn : (0 : ℝ) < n := by exact_mod_cast x.pos
  have hc := C₀_pos K
  have h1 := abs_le.1 (hlev x t ht)
  have h2 : (∑ y, Dt K P t x y) / n ≤ (∑ k, Dle K Z.R P T (cl K Z.R P t x) x k) / n := by
    gcongr with y _
    exact Dt_le_Dle ht le_rfl y
  have h3 : (∑ k, Dle K Z.R P T (cl K Z.R P t x) x k) / n - (∑ y, Dt K P t x y) / n ≤ (K.C₀ + 1) / Z.R := by
    rw [← sub_div, div_le_iff₀ hn, ← sum_sub_distrib]
    refine le_trans ?_ ((sum_strip hB x (cl K Z.R P t x) hc.le).trans (step_le (by linarith) hL))
    refine sum_le_sum fun y _ => le_trans ?_ (Dle_step hB Z.R _ x y)
    exact sub_le_sub_left (Dle_le_Dt le_rfl y) _
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

theorem tab_lam_near (hB : Basic K P T) (hL : LargeR K Z n) (hlev : LevOk K ε P T) {a : Option (Kp f)} {x : Fin n}
    (hx : x ∈ row f x₀ a) {t : ℕ} (ht : t ≤ T) (y : Fin n) :
    |lam K P t x - (tab f x₀ K Z P T e e' eh).lam a (cl K Z.R P t x)| ≤
      (K.C₀ + 1) / Z.R + ε + dL f K Z P T (cl K Z.R P t x) a x y := by
  rw [tab_lam hB hx]
  exact (abs_sub_le _ _ _).trans (add_le_add_left (lam_near hB hL hlev ht x) _)

theorem tab_lam_nonneg (hB : Basic K P T) (a : Option (Kp f)) (i : ℕ) :
    0 ≤ (tab f x₀ K Z P T e e' eh).lam a i := by
  obtain ⟨x, hx⟩ := row_nonempty f x₀ a
  rw [tab_lam hB hx]
  exact div_nonneg (sum_nonneg fun k _ => rk_nonneg f a (Dle_nonneg _ _ _ _ _) _ _) (by positivity)

theorem lam_nonneg' (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : 0 ≤ lam K P t x := by
  unfold lam; positivity

theorem hb_near (hB : Basic K P T) (hL : LargeR K Z n) (hlev : LevOk K ε P T) {a : Option (Kp f)} {x : Fin n}
    (hx : x ∈ row f x₀ a) {t : ℕ} (ht : t ≤ T) (y : Fin n) :
    |K.hb (lam K P t x) - K.hb ((tab f x₀ K Z P T e e' eh).lam a (cl K Z.R P t x))| ≤
      (K.C₀ + 1) / Z.R + ε + dL f K Z P T (cl K Z.R P t x) a x y :=
  (K.hb_lip _ _ (lam_nonneg' _ _ _ _) (tab_lam_nonneg hB a _)).trans (tab_lam_near hB hL hlev hx ht y)

theorem dS_nonneg (i j : ℕ) (a : Option (Kp f)) (x y : Fin n) : 0 ≤ dS f K Z P T i j a x y := abs_nonneg _
theorem dL_nonneg (i : ℕ) (a : Option (Kp f)) (x y : Fin n) : 0 ≤ dL f K Z P T i a x y := abs_nonneg _
theorem dU_nonneg (i : ℕ) (a : Option (Kp f)) (x y : Fin n) : 0 ≤ dU f K Z P T i a x y := abs_nonneg _
theorem dQ_nonneg (i j : ℕ) (a : Option (Kp f)) (x y : Fin n) : 0 ≤ dQ f K Z P T i j a x y := abs_nonneg _

/-- The errors of the averages in `S` and `λ`, added over all cells. -/
noncomputable def wA (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (a : Option (Kp f))
    (x y : Fin n) : ℝ :=
  ∑ i ∈ Icc 1 (Z.N K), (∑ j ∈ Icc 1 (Z.N K), dS f K Z P T i j a x y + dL f K Z P T i a x y)

theorem wA_ge {i j : ℕ} (hi : i ∈ Icc 1 (Z.N K)) (hj : j ∈ Icc 1 (Z.N K)) (a : Option (Kp f)) (x y : Fin n) :
    dS f K Z P T i j a x y + dL f K Z P T i a x y ≤ wA f K Z P T a x y := by
  have h1 := single_le_sum (f := fun i => ∑ j ∈ Icc 1 (Z.N K), dS f K Z P T i j a x y + dL f K Z P T i a x y)
    (fun i _ => add_nonneg (sum_nonneg fun j _ => dS_nonneg _ _ _ _ _) (dL_nonneg _ _ _ _)) hi
  have h2 := single_le_sum (f := fun j => dS f K Z P T i j a x y) (fun j _ => dS_nonneg _ _ _ _ _) hj
  exact (add_le_add_left h2 _).trans h1

theorem wA_nonneg (a : Option (Kp f)) (x y : Fin n) : 0 ≤ wA f K Z P T a x y :=
  sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => dS_nonneg _ _ _ _ _) (dL_nonneg _ _ _ _)

/-- `ρ` of the table is at most the number `m` in the balance, up to the errors. -/
theorem rho_le (hB : Basic K P T) (hL : LargeR K Z n) (hlev : LevOk K ε P T) {a : Option (Kp f)} {x : Fin n}
    (hx : x ∈ row f x₀ a) {t : ℕ} (ht : t ≤ T) (y : Fin n) {m d : ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h1 : 1 - (Sci K Z.R P T x y (cl K Z.R P t x) (cl K Z.R P t y) + C / Z.R + d) ≤ m) (h2 : K.hb (lam K P t x) ≤ m)
    (h3 : K.η ≤ m) :
    (tab f x₀ K Z P T e e' eh).rho K.hb K.η a (Jc f y) (cl K Z.R P t x) (cl K Z.R P t y) ≤
      m + (c₀ K Z C ε + d + wA f K Z P T a x y) := by
  have hc := C₀_pos K
  have hR := R_pos' Z
  have h4 := wA_ge (P := P) (T := T) (f := f) (cl_mem hB Z ht x) (cl_mem hB Z ht y) a x y
  have h5 := dS_nonneg (f := f) (K := K) (Z := Z) (P := P) (T := T) (cl K Z.R P t x) (cl K Z.R P t y) a x y
  have h6 := dL_nonneg (f := f) (K := K) (Z := Z) (P := P) (T := T) (cl K Z.R P t x) a x y
  have e1 : c₀ K Z C ε = C / Z.R + ((K.C₀ + 1) / Z.R + ε) := by unfold c₀; ring
  have h7 : 0 ≤ C / Z.R := by positivity
  have h8 : 0 ≤ (K.C₀ + 1) / Z.R := by positivity
  unfold Sys.rho
  refine max_le ?_ (max_le ?_ ?_)
  · rw [tab_S hB hx]
    have h9 := (abs_le.1 (le_refl (dS f K Z P T (cl K Z.R P t x) (cl K Z.R P t y) a x y))).2
    unfold Sr at h9
    linarith
  · have h9 := (abs_le.1 (hb_near (x₀ := x₀) (e := e) (e' := e') (eh := eh) hB hL hlev hx ht y)).1
    linarith
  · linarith

/-! ### (S3) -/

/-- The errors that belong to pairs in (S3). `dd` is the error of `S` before the averages, `Δ` that of `F`. -/
noncomputable def w₃ (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (C ε : ℝ)
    (dd Δ : Option (Kp f) → Fin n → Fin n → ℝ) (a : Option (Kp f)) (x y : Fin n) : ℝ :=
  4 * K.β * (K.C₀ * (c₀ K Z C ε + dd a x y + wA f K Z P T a x y) +
    (∑ i ∈ Icc 1 (Z.N K), dU f K Z P T i a x y + K.C₀ ^ 2 * (if x = y then 1 else 0) + K.C₀ / n * ∑ k, Δ a k y))

/-- What is used about the row `a` in (S3). -/
structure RowIn (f : Fin n → Fin M) (x₀ : Fin n) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (C : ℝ)
    (dd Δ : Option (Kp f) → Fin n → Fin n → ℝ) (E₀ E₁ : Option (Kp f) → ℝ) (a : Option (Kp f)) : Prop where
  dd_nonneg : ∀ x y, 0 ≤ dd a x y
  Δ_nonneg : ∀ x y, 0 ≤ Δ a x y
  E₀_nonneg : 0 ≤ E₀ a
  E₁_nonneg : 0 ≤ E₁ a
  free : ∃ m : Fin n → ℕ → Fin n → ℝ,
    (∀ x ∈ row f x₀ a, ∀ t < T, ∀ y, s(x, y) ∈ (P t).free →
      1 - (Sci K Z.R P T x y (cl K Z.R P t x) (cl K Z.R P t y) + C / Z.R + dd a x y) ≤ m x t y ∧
        K.hb (lam K P t x) ≤ m x t y ∧ K.η ≤ m x t y) ∧
    ∀ B, ∀ i ∈ Icc 1 (Z.N K), -E₀ a ≤ ∑ x ∈ row f x₀ a, ∑ t ∈ range T, ∑ y ∈ row f x₀ (some B),
      if s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i then 1 - K.βn n * gs K P t * m x t y else 0
  hits : ∃ F : ℕ → Fin n → Fin n → ℝ,
    (∀ t < T, ∀ k y, Dle K Z.R P T (cl K Z.R P t k - 1) k y - Δ a k y ≤ F t k y) ∧
    ∀ B, ∀ i ∈ Icc 1 (Z.N K), -E₁ a ≤ ∑ x ∈ row f x₀ a,
      (HC K Z P T x (row f x₀ (some B)) i - K.βn n / n * HP K Z P T F x (row f x₀ (some B)) i)

theorem tab_rho_nonneg (a : Option (Kp f)) (B : Kp f) (i j : ℕ) :
    0 ≤ (tab f x₀ K Z P T e e' eh).rho K.hb K.η a B i j :=
  K.η_pos.le.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem tab_U_nonneg (hB : Basic K P T) (a : Option (Kp f)) (B : Kp f) (i : ℕ) :
    0 ≤ (tab f x₀ K Z P T e e' eh).U a B i := by
  obtain ⟨y, rfl⟩ := exists_Jc f B
  obtain ⟨x, hx⟩ := row_nonempty f x₀ a
  rw [tab_U hB hx]
  exact div_nonneg (sum_nonneg fun k _ => sum_nonneg fun j _ => mul_nonneg
    (rk_nonneg f a (Dij_nonneg _ _ _ _ _ _) _ _) (avgK_nonneg f (Dle_nonneg _ _ _ _ _) _ _)) (by positivity)

/-- (S3) for the row `a`. -/
theorem tab_s3 (hB : Basic K P T) (hL : LargeR K Z n) (hlev : LevOk K ε P T) (hb1 : K.β ≤ K.βn n)
    (hb2 : K.βn n ≤ 4 * K.β) (hC : 0 ≤ C) (hε : 0 ≤ ε) {dd Δ : Option (Kp f) → Fin n → Fin n → ℝ}
    {E₀ E₁ : Option (Kp f) → ℝ} {a : Option (Kp f)} (h : RowIn f x₀ K Z P T C dd Δ E₀ E₁ a) (B : Kp f) {i : ℕ}
    (hi : i ∈ Icc 1 (Z.N K)) :
    (tab f x₀ K Z P T e e' eh).H a B i ≤
      1 - K.β * ∑ i' ∈ Icc 1 i, ∑ j ∈ Icc 1 (Z.N K), (tab f x₀ K Z P T e e' eh).rho K.hb K.η a B i' j *
          (tab f x₀ K Z P T e e' eh).D a B i' j
        - K.β * ∑ i' ∈ Icc 1 i, (tab f x₀ K Z P T e e' eh).H a B i' * (tab f x₀ K Z P T e e' eh).U a B i'
        + errOf f x₀ (fun a _ => Z.N K * E₀ a + Z.N K * E₁ a) (w₃ f K Z P T C ε dd Δ) a B := by
  have hc := C₀_pos K
  have hR := R_pos' Z
  have hiN := (mem_Icc.1 hi).2
  have hc0 : 0 ≤ c₀ K Z C ε := by unfold c₀; positivity
  obtain ⟨m, hm, hmE⟩ := h.free
  obtain ⟨F, hF, hFE⟩ := h.hits
  have hA := row_nonempty f x₀ a
  have hY := row_nonempty f x₀ (some B)
  set A := row f x₀ a with hAdef
  set Y := row f x₀ (some B) with hYdef
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast card_pos.2 hY
  have hw0 : ∀ x y, 0 ≤ c₀ K Z C ε + dd a x y + wA f K Z P T a x y := fun x y =>
    add_nonneg (add_nonneg hc0 (h.dd_nonneg x y)) (wA_nonneg a x y)
  -- free claims
  have h1 := free_lower hB hb1 hb2 A Y m (fun i' j => (tab f x₀ K Z P T e e' eh).rho K.hb K.η a B i' j)
    (fun x y => c₀ K Z C ε + dd a x y + wA f K Z P T a x y) h.E₀_nonneg (fun i' j => tab_rho_nonneg a B i' j) hw0
    (by
      intro x hx t ht y hy hf
      obtain ⟨h1, h2, h3⟩ := hm x hx t ht y hf
      have h4 := rho_le (e := e) (e' := e') (eh := eh) hB hL hlev hx ht.le y (h.dd_nonneg x y) hC hε h1 h2 h3
      rw [(mem_row_some f x₀).1 hy] at h4
      linarith)
    (hmE B) hiN
  -- hits
  have h2 := hits_lower hB hb1 hb2 x₀.pos A Y h.Δ_nonneg hF (u := fun i' => (tab f x₀ K Z P T e e' eh).U a B i')
    (fun i' => tab_U_nonneg hB a B i') (v := fun i' => dU f K Z P T i' a) (fun i' x y => dU_nonneg i' a x y)
    (by
      intro i' x hx y hy
      have h4 := tab_U (Z := Z) (e := e) (e' := e') (eh := eh) hB hx y i'
      rw [(mem_row_some f x₀).1 hy] at h4
      have h5 := (abs_le.1 (le_refl (dU f K Z P T i' a x y))).1
      rw [h4]
      unfold Ur at h5
      linarith)
    h.E₁_nonneg (hFE B) hiN
  -- counting
  have h3 : ∑ i' ∈ Icc 1 i, ∑ x ∈ A, FC K Z P T x Y i' + ∑ i' ∈ Icc 1 i, ∑ x ∈ A, HC K Z P T x Y i' ≤
      A.card * Y.card * (1 - (tab f x₀ K Z P T e e' eh).H a B i) := by
    have h4 := sum_le_sum fun x (_ : x ∈ A) => count_le (Z := Z) hB x Y i
    rw [sum_comm] at h4
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h4
    have h5 := av_mul hA hY (Hi K Z.R P T i)
    have h6 : (tab f x₀ K Z P T e e' eh).H a B i = av A Y (Hi K Z.R P T i) := rfl
    rw [h6, mul_sub, h5, mul_one]
    exact h4
  have e1 : ∀ i' j, ∑ x ∈ A, ∑ y ∈ Y, Dij K Z.R P T i' j x y =
      A.card * Y.card * (tab f x₀ K Z P T e e' eh).D a B i' j := fun i' j => (av_mul hA hY _).symm
  have e2 : ∀ i', ∑ x ∈ A, ∑ y ∈ Y, Hi K Z.R P T i' x y =
      A.card * Y.card * (tab f x₀ K Z P T e e' eh).H a B i' := fun i' => (av_mul hA hY _).symm
  simp only [e1, e2] at h1 h2
  have e3 : ∑ i' ∈ Icc 1 i, ∑ j ∈ Icc 1 (Z.N K), (tab f x₀ K Z P T e e' eh).rho K.hb K.η a B i' j *
      (A.card * Y.card * (tab f x₀ K Z P T e e' eh).D a B i' j) = A.card * Y.card *
      ∑ i' ∈ Icc 1 i, ∑ j ∈ Icc 1 (Z.N K), (tab f x₀ K Z P T e e' eh).rho K.hb K.η a B i' j *
          (tab f x₀ K Z P T e e' eh).D a B i' j := by
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e4 : ∑ i' ∈ Icc 1 i, (tab f x₀ K Z P T e e' eh).U a B i' *
      (A.card * Y.card * (tab f x₀ K Z P T e e' eh).H a B i') = A.card * Y.card *
      ∑ i' ∈ Icc 1 i, (tab f x₀ K Z P T e e' eh).H a B i' * (tab f x₀ K Z P T e e' eh).U a B i' := by
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e3] at h1
  rw [e4] at h2
  have e5 : (A.card : ℝ) * Y.card * errOf f x₀ (fun a _ => Z.N K * E₀ a + Z.N K * E₁ a) (w₃ f K Z P T C ε dd Δ) a B =
      Z.N K * E₀ a + 4 * K.β * (K.C₀ * ∑ x ∈ A, ∑ y ∈ Y, (c₀ K Z C ε + dd a x y + wA f K Z P T a x y)) +
      (Z.N K * E₁ a + 4 * K.β * ∑ x ∈ A, ∑ y ∈ Y, (∑ i' ∈ Icc 1 (Z.N K), dU f K Z P T i' a x y +
        K.C₀ ^ 2 * (if x = y then 1 else 0) + K.C₀ / n * ∑ k, Δ a k y)) := by
    unfold errOf
    rw [← hAdef, ← hYdef, mul_div_cancel₀ _ (by positivity)]
    have e6 : ∑ x ∈ A, ∑ y ∈ Y, w₃ f K Z P T C ε dd Δ a x y =
        4 * K.β * (K.C₀ * ∑ x ∈ A, ∑ y ∈ Y, (c₀ K Z C ε + dd a x y + wA f K Z P T a x y)) +
        4 * K.β * ∑ x ∈ A, ∑ y ∈ Y, (∑ i' ∈ Icc 1 (Z.N K), dU f K Z P T i' a x y +
          K.C₀ ^ 2 * (if x = y then 1 else 0) + K.C₀ / n * ∑ k, Δ a k y) := by
      unfold w₃
      simp only [← mul_sum]
      rw [← mul_add]
      congr 1
      simp only [mul_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
    rw [e6]; ring
  have hAY : (0 : ℝ) < A.card * Y.card := by positivity
  refine le_of_mul_le_mul_left ?_ hAY
  rw [mul_add, e5]
  linarith

/-! ### (S4) -/

/-- The errors that belong to pairs in (S4), except `ω'`. -/
noncomputable def w₄ (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (i : ℕ) (a : Option (Kp f))
    (x y : Fin n) : ℝ :=
  eB K * (if x = y then 1 else 0) + K.β * ∑ j ∈ range (Z.N K + 1), dQ f K Z P T i j a x y

/-- (S4) for the row `a`. -/
theorem tab_s4 (hB : Basic K P T) (hτ : TauNear f K Z P T) (hb1 : K.β ≤ K.βn n) (hb2 : K.βn n ≤ 4 * K.β)
    {E₄ : Option (Kp f) → Kp f → ℝ} {a : Option (Kp f)} {B : Kp f} (hE₄ : 0 ≤ E₄ a B) {i : ℕ}
    (hi : i ∈ Icc 1 (Z.N K))
    (h : ∑ x ∈ row f x₀ a, ∑ y ∈ row f x₀ (some B) ∩ Ot P (tauN K Z.R P T x i) x, Wt K P (tauN K Z.R P T x i) x y ≤
      (row f x₀ a).card * (row f x₀ (some B)).card + E₄ a B) {j : ℕ} (hj : j ≤ Z.N K)
    (hij : (tab f x₀ K Z P T e e' eh).τ (some B) j ≤ (tab f x₀ K Z P T e e' eh).τ a i + 5 / Z.R) :
    (tab f x₀ K Z P T e e' eh).H a B i ≤ Real.exp (-K.β * Qa (tab f x₀ K Z P T e e' eh) a B i j) +
      (errOf f x₀ E₄ (w₄ f K Z P T i) a B + errOf f x₀ (fun _ _ => 0) (fun _ x y => K.β * omw K Z P T i x y) a B) := by
  have hβ := β_pos' K
  have hA := row_nonempty f x₀ a
  have hY := row_nonempty f x₀ (some B)
  set A := row f x₀ a with hAdef
  set Y := row f x₀ (some B) with hYdef
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast card_pos.2 hY
  have hAY : (0 : ℝ) < A.card * Y.card := by positivity
  have he : 0 ≤ eB K := (Real.exp_pos _).le
  have hQ : 0 ≤ Qa (tab f x₀ K Z P T e e' eh) a B i j := by
    obtain ⟨x, hx⟩ := hA
    obtain ⟨y, hy⟩ := hY
    rw [← (mem_row_some f x₀).1 hy, tab_Q hB hx]
    exact div_nonneg (sum_nonneg fun k _ => mul_nonneg (rk_nonneg f a (Dle_nonneg _ _ _ _ _) _ _)
      (avgK_nonneg f (Dle_nonneg _ _ _ _ _) _ _)) (by positivity)
  have hS : 0 ≤ ∑ x ∈ A, ∑ y ∈ Y, eB K * (if x = y then 1 else 0) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg he (by split_ifs <;> norm_num)
  have h1 := exp_upper (K := K) (Z := Z) (P := P) (T := T) hB hb1 (A := A) (Y := Y) (i := i) (j := j)
    (by
      intro x hx y hy
      have h1 := le_tab_τ (x₀ := x₀) (e := e) (e' := e') (eh := eh) hτ hy hj
      have h2 := tab_τ_le (K := K) (Z := Z) (P := P) (T := T) (e := e) (e' := e') (eh := eh) hx i
      have h3 : (6 : ℝ) / Z.R = 5 / Z.R + 1 / Z.R := by ring
      linarith) hQ
    (dq := fun x y => ∑ j ∈ range (Z.N K + 1), dQ f K Z P T i j a x y)
    (fun x y => sum_nonneg fun j _ => dQ_nonneg _ _ _ _ _)
    (by
      intro x hx y hy
      have h1 := single_le_sum (f := fun j => dQ f K Z P T i j a x y) (fun j _ => dQ_nonneg _ _ _ _ _)
        (show j ∈ range (Z.N K + 1) from mem_range.2 (Nat.lt_succ_of_le hj))
      have h2 := (abs_le.1 (le_refl (dQ f K Z P T i j a x y))).1
      have h3 := tab_Q (Z := Z) (e := e) (e' := e') (eh := eh) hB hx y i j
      rw [(mem_row_some f x₀).1 hy] at h3
      rw [h3]
      unfold Qr at h2
      linarith)
    (E₂ := E₄ a B + ∑ x ∈ A, ∑ y ∈ Y, eB K * (if x = y then 1 else 0)) (add_nonneg hE₄ hS)
    (by
      refine (sum_le_sum fun x _ => sum_Hi_Wt_le hB hb2 (mem_Icc.1 hi).1 x Y).trans ?_
      rw [sum_add_distrib]
      linarith)
  have e1 : ∑ x ∈ A, ∑ y ∈ Y, Hi K Z.R P T i x y =
      A.card * Y.card * (tab f x₀ K Z P T e e' eh).H a B i := (av_mul hA hY _).symm
  rw [e1] at h1
  refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hAY
  unfold errOf
  rw [← hAdef, ← hYdef, mul_add, mul_add, mul_div_cancel₀ _ hAY.ne', mul_div_cancel₀ _ hAY.ne']
  unfold w₄
  simp only [sum_add_distrib, ← mul_sum]
  ring

end TriangleGame.SysForAux
