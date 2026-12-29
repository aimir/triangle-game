module

public import TriangleGame.Board.SysForTab

/-!
# (S4): the share of the open pairs and the common neighbours
-/

@[expose] public section

open Finset

namespace TriangleGame.SysForAux

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T : ℕ}

theorem β_pos' (K : Cst) : 0 < K.β := by linarith [K.β_gt]

theorem Qt_le (hB : Basic K P T) {t : ℕ} (ht : t ≤ T) (x y : Fin n) : Qt K P t x y ≤ K.C₀ ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast x.pos
  have hc := C₀_pos K
  unfold Qt
  rw [div_le_iff₀ hn]
  refine (sum_le_sum fun z _ => mul_le_mul (Dt_le hB ht x z) (Dt_le hB ht y z) (Dt_nonneg _ _ _ _ _) hc.le).trans
    (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem Qt_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ Qt K P t x y :=
  div_nonneg (sum_nonneg fun z _ => mul_nonneg (Dt_nonneg _ _ _ _ _) (Dt_nonneg _ _ _ _ _)) (by positivity)

/-- A bound for all weights `W`. -/
noncomputable def eB (K : Cst) : ℝ := Real.exp (4 * K.β * K.C₀ ^ 2)

theorem Wt_le (hB : Basic K P T) (hb2 : K.βn n ≤ 4 * K.β) {t : ℕ} (ht : t ≤ T) (x y : Fin n) :
    Wt K P t x y ≤ eB K := by
  have := β_pos' K
  exact Real.exp_le_exp.2 (mul_le_mul hb2 (Qt_le hB ht x y) (Qt_nonneg _ _ _ _ _) (by positivity))

theorem Wt_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ Wt K P t x y := (Real.exp_pos _).le

/-- The pairs that count in `H^i` are open at the time at which the clock of `x` passes the cell `i`. -/
theorem sum_Hi_Wt_le (hB : Basic K P T) (hb2 : K.βn n ≤ 4 * K.β) {i : ℕ} (hi : 1 ≤ i) (x : Fin n) (Y : Finset (Fin n)) :
    ∑ y ∈ Y, Hi K Z.R P T i x y * Wt K P (tauN K Z.R P T x i) x y ≤
      ∑ y ∈ Y ∩ Ot P (tauN K Z.R P T x i) x, Wt K P (tauN K Z.R P T x i) x y +
        ∑ y ∈ Y, eB K * (if x = y then 1 else 0) := by
  have hT := tauN_le K Z.R P T x i
  rw [← filter_mem_eq_inter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have h1 := Wt_le hB hb2 hT x y
  have h2 := Wt_nonneg K P (tauN K Z.R P T x i) x y
  have h3 := Hi_nonneg K Z.R P T i x y
  have h4 := Hi_le_one K Z.R P T i x y
  have h5 : Hi K Z.R P T i x y * Wt K P (tauN K Z.R P T x i) x y ≤ Wt K P (tauN K Z.R P T x i) x y :=
    mul_le_of_le_one_left h2 h4
  by_cases hy : y ∈ Ot P (tauN K Z.R P T x i) x
  · rw [ite_eq_left hy]
    split_ifs <;> linarith
  · rw [ite_eq_right hy]
    by_cases hxy : x = y
    · rw [ite_eq_left hxy]; linarith
    · have h9 : Hi K Z.R P T i x y = 0 := by
        by_contra h
        exact hy (open_of_Hi hxy hT (cl_tauN hi x) h)
      rw [ite_eq_right hxy, h9]; linarith

/-- The turns between the time at which the clock of `x` passes the cell `i` and `6nq/R` turns later. -/
noncomputable def win (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (i : ℕ) : Finset ℕ :=
  (range T).filter fun s => tauN K Z.R P T x i ≤ s ∧ (s : ℝ) ≤ tauN K Z.R P T x i + 6 * (n * K.q n) / Z.R

/-- The error `ω'` of the proof of (S4). -/
noncomputable def omw (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (i : ℕ) (x y : Fin n) : ℝ :=
  K.C₀ ^ 2 / n * (3 * K.q n +
    (univ.filter fun z => s(y, z) ∈ (win K Z P T x i).biUnion fun s => insert (P s).m (P s).cl).card)

theorem omw_nonneg (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (i : ℕ) (x y : Fin n) : 0 ≤ omw K Z P T i x y := by
  unfold omw; positivity

theorem Qci_sub_Qt_le (hB : Basic K P T) {i j : ℕ} {x y : Fin n}
    (hτ : tau K Z.R P T y j ≤ tau K Z.R P T x i + 6 / Z.R) :
    Qci K Z P T x y i j - Qt K P (tauN K Z.R P T x i) x y ≤ omw K Z P T i x y := by
  classical
  have hc := C₀_pos K
  have hn : (0 : ℝ) < n := by exact_mod_cast x.pos
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast q_pos' K x.pos
  have hnq : (0 : ℝ) < n * K.q n := by positivity
  set a := tauN K Z.R P T x i with ha
  have haT : a ≤ T := tauN_le _ _ _ _ _ _
  let E₁ : Finset (Pr n) := if a < T then insert (P a).m (P a).cl else ∅
  let E₂ : Finset (Pr n) := (win K Z P T x i).biUnion fun s => insert (P s).m (P s).cl
  have h1 : ∀ z, Dle K Z.R P T i x z ≤ Dt K P a x z + if s(x, z) ∈ E₁ then K.C₀ else 0 := by
    intro z
    rw [Dle_eq, Dt_eq]
    refine (DS_le_add hB (range a) (filter_subset _ _) x z).trans (add_le_add_right ?_ _)
    split_ifs with h h' h'
    · exact le_rfl
    · obtain ⟨s, hs, h3⟩ := h
      simp only [mem_sdiff, mem_filter, mem_range, not_lt] at hs
      have h4 : s = a := le_antisymm (le_tauN hs.1.1.le hs.1.2) hs.2
      subst h4
      refine absurd ?_ h'
      simp only [E₁, ite_eq_left hs.1.1]
      exact free_closed hB hs.1.1 h3
    · exact hc.le
    · exact le_rfl
  have h2 : ∀ z, Dle K Z.R P T j y z ≤ Dt K P a y z + if s(y, z) ∈ E₂ then K.C₀ else 0 := by
    intro z
    rw [Dle_eq, Dt_eq]
    refine (DS_le_add hB (range a) (filter_subset _ _) y z).trans (add_le_add_right ?_ _)
    split_ifs with h h' h'
    · exact le_rfl
    · obtain ⟨s, hs, h3⟩ := h
      simp only [mem_sdiff, mem_filter, mem_range, not_lt] at hs
      refine absurd (mem_biUnion.2 ⟨s, mem_filter.2 ⟨mem_range.2 hs.1.1, hs.2, ?_⟩, free_closed hB hs.1.1 h3⟩) h'
      have h4 : (s : ℝ) ≤ tauN K Z.R P T y j := by exact_mod_cast le_tauN hs.1.1.le hs.1.2
      unfold tau at hτ
      rw [div_add' _ _ _ hnq.ne', div_le_div_iff_of_pos_right hnq] at hτ
      refine h4.trans (hτ.trans (le_of_eq ?_))
      ring
    · exact hc.le
    · exact le_rfl
  have h3 : ∀ z, Dle K Z.R P T i x z * Dle K Z.R P T j y z ≤ Dt K P a x z * Dt K P a y z +
      K.C₀ ^ 2 * ((if s(x, z) ∈ E₁ then 1 else 0) + (if s(y, z) ∈ E₂ then 1 else 0)) := by
    intro z
    have h4 := h1 z
    have h5 := h2 z
    have h6 := Dt_nonneg K P a x z
    have h7 := Dle_nonneg K Z.R P T j y z
    have h8 := Dt_le hB haT x z
    have h9 := Dle_le hB Z.R j y z
    have h10 : (0 : ℝ) ≤ if s(x, z) ∈ E₁ then K.C₀ else 0 := by split_ifs <;> [exact hc.le; exact le_rfl]
    have h11 : (0 : ℝ) ≤ if s(y, z) ∈ E₂ then K.C₀ else 0 := by split_ifs <;> [exact hc.le; exact le_rfl]
    have e1 : (if s(x, z) ∈ E₁ then K.C₀ else 0) = K.C₀ * if s(x, z) ∈ E₁ then 1 else 0 := by split_ifs <;> simp
    have e2 : (if s(y, z) ∈ E₂ then K.C₀ else 0) = K.C₀ * if s(y, z) ∈ E₂ then 1 else 0 := by split_ifs <;> simp
    calc Dle K Z.R P T i x z * Dle K Z.R P T j y z
        ≤ (Dt K P a x z + if s(x, z) ∈ E₁ then K.C₀ else 0) * Dle K Z.R P T j y z := mul_le_mul_of_nonneg_right h4 h7
      _ = Dt K P a x z * Dle K Z.R P T j y z + (if s(x, z) ∈ E₁ then K.C₀ else 0) * Dle K Z.R P T j y z := add_mul _ _ _
      _ ≤ Dt K P a x z * (Dt K P a y z + if s(y, z) ∈ E₂ then K.C₀ else 0) +
          (if s(x, z) ∈ E₁ then K.C₀ else 0) * K.C₀ := by gcongr
      _ = Dt K P a x z * Dt K P a y z + Dt K P a x z * (if s(y, z) ∈ E₂ then K.C₀ else 0) +
          (if s(x, z) ∈ E₁ then K.C₀ else 0) * K.C₀ := by ring
      _ ≤ Dt K P a x z * Dt K P a y z + K.C₀ * (if s(y, z) ∈ E₂ then K.C₀ else 0) +
          (if s(x, z) ∈ E₁ then K.C₀ else 0) * K.C₀ := by gcongr
      _ = _ := by rw [e1, e2]; ring
  have h4 : ((univ.filter fun z => s(x, z) ∈ E₁).card : ℝ) ≤ 3 * K.q n := by
    have h5 : ((univ.filter fun z => s(x, z) ∈ E₁).card : ℝ) ≤ E₁.card := by exact_mod_cast card_at_le E₁ x
    refine h5.trans ?_
    simp only [E₁]
    split_ifs with h
    · exact hB.closed_card a h
    · simp
  unfold Qci Qt omw
  rw [← sub_div, div_le_iff₀ hn, ← sum_sub_distrib]
  calc ∑ z, (Dle K Z.R P T i x z * Dle K Z.R P T j y z - Dt K P a x z * Dt K P a y z)
      ≤ ∑ z, K.C₀ ^ 2 * ((if s(x, z) ∈ E₁ then 1 else 0) + (if s(y, z) ∈ E₂ then 1 else 0)) :=
        sum_le_sum fun z _ => sub_le_iff_le_add'.2 (h3 z)
    _ = K.C₀ ^ 2 * ((univ.filter fun z => s(x, z) ∈ E₁).card + (univ.filter fun z => s(y, z) ∈ E₂).card) := by
        rw [← mul_sum, sum_add_distrib, sum_boole, sum_boole]
    _ ≤ K.C₀ ^ 2 * (3 * K.q n + (univ.filter fun z => s(y, z) ∈ E₂).card) := by gcongr
    _ = _ := by field_simp; rfl

/-- `ω'` is small on average over `y`, for every single `x`. -/
theorem sum_omw_le (hB : Basic K P T) (hb2 : K.βn n ≤ 4 * K.β) (hL : LargeR K Z n) (i : ℕ) (x : Fin n) :
    ∑ y, omw K Z P T i x y ≤ K.C₀ ^ 2 * (144 * K.β + 3) / Z.R * n := by
  have hc := C₀_pos K
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast x.pos
  have hn : (0 : ℝ) < n := by linarith
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast q_pos' K x.pos
  have hR := R_pos' Z
  set E₂ : Finset (Pr n) := (win K Z P T x i).biUnion fun s => insert (P s).m (P s).cl with hE₂
  have h1 : ((win K Z P T x i).card : ℝ) ≤ 6 * (n * K.q n) / Z.R + 1 := by
    have h2 : win K Z P T x i ⊆ Icc (tauN K Z.R P T x i) (tauN K Z.R P T x i + ⌊6 * ((n : ℝ) * K.q n) / Z.R⌋₊) := by
      intro s hs
      obtain ⟨-, h3, h4⟩ := mem_filter.1 hs
      refine mem_Icc.2 ⟨h3, ?_⟩
      have h5 : ((s - tauN K Z.R P T x i : ℕ) : ℝ) ≤ 6 * ((n : ℝ) * K.q n) / Z.R := by
        rw [Nat.cast_sub h3]; linarith
      have := Nat.le_floor h5
      omega
    have h3 := card_le_card h2
    rw [Nat.card_Icc] at h3
    have h4 := Nat.floor_le (show 0 ≤ 6 * ((n : ℝ) * K.q n) / Z.R by positivity)
    have h6 : (win K Z P T x i).card ≤ ⌊6 * ((n : ℝ) * K.q n) / Z.R⌋₊ + 1 := by omega
    have h5 : ((win K Z P T x i).card : ℝ) ≤ ⌊6 * ((n : ℝ) * K.q n) / Z.R⌋₊ + 1 := by exact_mod_cast h6
    linarith
  have h2 : (E₂.card : ℝ) ≤ (6 * (n * K.q n) / Z.R + 1) * (3 * K.q n) := by
    have h3 : (E₂.card : ℝ) ≤ ∑ s ∈ win K Z P T x i, ((insert (P s).m (P s).cl).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine h3.trans ((sum_le_sum fun s hs => hB.closed_card s (mem_range.1 (mem_filter.1 hs).1)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : ∑ y, ((univ.filter fun z => s(y, z) ∈ E₂).card : ℝ) ≤ 2 * E₂.card := by exact_mod_cast sum_card_at_le E₂
  have h4 : ∑ y, omw K Z P T i x y = K.C₀ ^ 2 / n *
      (3 * K.q n * n + ∑ y, ((univ.filter fun z => s(y, z) ∈ E₂).card : ℝ)) := by
    unfold omw
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h4]
  have h5 : (K.q n : ℝ) ^ 2 ≤ 4 * K.β * n := by
    unfold Cst.βn at hb2; rwa [div_le_iff₀ hn] at hb2
  have h6 : 3 * (K.q n : ℝ) ≤ n / Z.R := by
    rw [le_div_iff₀ hR]
    refine le_trans ?_ hL
    have : 3 * (1 : ℝ) * K.q n * Z.R ≤ 3 * (K.C₀ + 1) * K.q n * Z.R := by gcongr; linarith
    linarith
  have h7 : 3 * (K.q n : ℝ) * n + ∑ y, ((univ.filter fun z => s(y, z) ∈ E₂).card : ℝ) ≤
      (144 * K.β + 3) / Z.R * n * n := by
    calc 3 * (K.q n : ℝ) * n + ∑ y, ((univ.filter fun z => s(y, z) ∈ E₂).card : ℝ)
        ≤ 3 * (K.q n : ℝ) * n + 2 * ((6 * (n * K.q n) / Z.R + 1) * (3 * K.q n)) := by linarith
      _ = 3 * (K.q n : ℝ) * n + 36 * n / Z.R * (K.q n : ℝ) ^ 2 + 2 * (3 * K.q n) := by ring
      _ ≤ n / Z.R * n + 36 * n / Z.R * (4 * K.β * n) + 2 * (n / Z.R * n) := by
          have h8 : 3 * (K.q n : ℝ) ≤ n / Z.R * n := h6.trans (le_mul_of_one_le_right (by positivity) hn1)
          gcongr
      _ = _ := by ring
  calc _ ≤ K.C₀ ^ 2 / n * ((144 * K.β + 3) / Z.R * n * n) := by gcongr
    _ = _ := by field_simp

/-- The inequality (S4) for the pairs in `A × Y`. `Q` is the density of the common neighbours in the table, `dq` the
error of the step to the averages, `E₂` the error of the upper bound for the weights. -/
theorem exp_upper (hB : Basic K P T) (hb1 : K.β ≤ K.βn n) {A Y : Finset (Fin n)} {i j : ℕ}
    (hτ : ∀ x ∈ A, ∀ y ∈ Y, tau K Z.R P T y j ≤ tau K Z.R P T x i + 6 / Z.R) {Q : ℝ} (hQ : 0 ≤ Q)
    {dq : Fin n → Fin n → ℝ} (hdq : ∀ x y, 0 ≤ dq x y) (hQd : ∀ x ∈ A, ∀ y ∈ Y, Q - dq x y ≤ Qci K Z P T x y i j)
    {E₂ : ℝ} (hE₂ : 0 ≤ E₂)
    (hE : ∑ x ∈ A, ∑ y ∈ Y, Hi K Z.R P T i x y * Wt K P (tauN K Z.R P T x i) x y ≤ A.card * Y.card + E₂) :
    ∑ x ∈ A, ∑ y ∈ Y, Hi K Z.R P T i x y ≤ A.card * Y.card * Real.exp (-K.β * Q) + E₂ +
      K.β * ∑ x ∈ A, ∑ y ∈ Y, (omw K Z P T i x y + dq x y) := by
  have hb := β_pos' K
  have h1 : ∀ x ∈ A, ∀ y ∈ Y, Hi K Z.R P T i x y ≤
      Real.exp (-K.β * Q) * (Hi K Z.R P T i x y * Wt K P (tauN K Z.R P T x i) x y) +
        K.β * (omw K Z P T i x y + dq x y) := by
    intro x hx y hy
    have h2 := Qci_sub_Qt_le hB (hτ x hx y hy)
    have h3 := hQd x hx y hy
    set u := omw K Z P T i x y + dq x y with hu
    have hu0 : 0 ≤ u := add_nonneg (omw_nonneg _ _ _ _ _ _ _) (hdq _ _)
    have h4 : 1 - K.β * u ≤ Real.exp (-K.β * Q) * Wt K P (tauN K Z.R P T x i) x y := by
      unfold Wt
      rw [← Real.exp_add]
      have h5 : -(K.β * u) ≤ -K.β * Q + K.βn n * Qt K P (tauN K Z.R P T x i) x y := by
        have h6 := mul_le_mul_of_nonneg_right hb1 (Qt_nonneg K P (tauN K Z.R P T x i) x y)
        have h7 : K.β * (Q - u) ≤ K.β * Qt K P (tauN K Z.R P T x i) x y :=
          mul_le_mul_of_nonneg_left (by linarith) hb.le
        linarith
      have h8 := Real.add_one_le_exp (-(K.β * u))
      have h9 := Real.exp_le_exp.2 h5
      linarith
    have h5 := Hi_nonneg K Z.R P T i x y
    have h6 := Hi_le_one K Z.R P T i x y
    have h7 := mul_le_mul_of_nonneg_left h4 h5
    have h8 : Hi K Z.R P T i x y * (K.β * u) ≤ K.β * u := mul_le_of_le_one_left (by positivity) h6
    linarith
  have h2 : ∑ x ∈ A, ∑ y ∈ Y, Hi K Z.R P T i x y ≤
      Real.exp (-K.β * Q) * ∑ x ∈ A, ∑ y ∈ Y, Hi K Z.R P T i x y * Wt K P (tauN K Z.R P T x i) x y +
        K.β * ∑ x ∈ A, ∑ y ∈ Y, (omw K Z P T i x y + dq x y) := by
    refine (sum_le_sum fun x hx => sum_le_sum fun y hy => h1 x hx y hy).trans (le_of_eq ?_)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
  have h3 : Real.exp (-K.β * Q) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h4 := mul_le_mul_of_nonneg_left hE (Real.exp_pos (-K.β * Q)).le
  have h5 : Real.exp (-K.β * Q) * E₂ ≤ E₂ := mul_le_of_le_one_left hE₂ h3
  linarith

end TriangleGame.SysForAux
