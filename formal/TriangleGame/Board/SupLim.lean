module

public import TriangleGame.Board.SupCells

/-!
# Limits in `n`, and errors that do not depend on the times
-/

@[expose] public section

open Finset

namespace TriangleGame

/-! ### The number `q` for large `n` -/

/-- `q = o(n)`. -/
theorem sup_q_small (K : Cst) {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ n ≥ N₀, (K.q n : ℝ) ≤ ε * n := by
  have hβ := K.β_gt
  obtain ⟨N₁, h₁⟩ := exists_nat_ge (4 * K.β / ε ^ 2)
  obtain ⟨N₂, h₂⟩ := exists_nat_ge (2 / ε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 : 4 * K.β / ε ^ 2 ≤ n := h₁.trans (Nat.cast_le.2 ((le_max_left _ _).trans hn))
  have h2 : 2 / ε ≤ n := h₂.trans (Nat.cast_le.2 ((le_max_right _ _).trans hn))
  rw [div_le_iff₀ (by positivity)] at h1 h2
  have h3 : √(K.β * n) ≤ ε / 2 * n := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h4 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (K.β * n))).le
  unfold Cst.q
  linarith

/-- `q² ≤ 2 β n`. -/
theorem sup_q_sq_le (K : Cst) {n : ℕ} (hn : 5 ≤ n) : (K.q n : ℝ) ^ 2 ≤ 2 * K.β * n := by
  have hβ := K.β_gt
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ K.β * n := by positivity
  have h1 : 3 ≤ √(K.β * n) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 := Real.sq_sqrt h0
  have h4 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (K.β * n))).le
  have h5 : (0 : ℝ) ≤ K.q n := Nat.cast_nonneg _
  have h6 : (K.q n : ℝ) ≤ √(K.β * n) + 1 := h4
  nlinarith

theorem sup_log_small {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ n ≥ N₀, 2 / Real.log n ^ 2 ≤ ε := by
  have h1 : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, h⟩ := Filter.eventually_atTop.1 (h1.eventually_ge_atTop (max 1 (2 / ε)))
  refine ⟨N₀, fun n hn => ?_⟩
  have h2 := h n hn
  have h3 : 1 ≤ Real.log n := (le_max_left _ _).trans h2
  have h4 : 2 / ε ≤ Real.log n := (le_max_right _ _).trans h2
  rw [div_le_iff₀ hε] at h4
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The error in the formula (5). -/
theorem sup_cell_small (K : Cst) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, K.C₀ * (6 * K.q n + 1) / n ≤ ε := by
  have hC := sup_C₀_pos K
  obtain ⟨N₀, h⟩ := sup_q_small K (ε := ε / (7 * K.C₀)) (by positivity)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 0 < n := (le_max_right _ _).trans hn
  have h1 := h n ((le_max_left _ _).trans hn)
  have h2 : (1 : ℝ) ≤ K.q n := by exact_mod_cast (Nat.cast_pos (α := ℝ)).1 (sup_q_pos K hn1)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  rw [div_le_iff₀ hn']
  have h3 : ε / (7 * K.C₀) * n * (7 * K.C₀) = ε * n := by field_simp
  have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 7 * K.C₀)
  rw [h3] at h4
  nlinarith

/-! ### The maximum over the times -/

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T : ℕ}

/-- If a sum is bounded for every choice of the parameters in a finite set, then there are bounds that do not depend on
the parameters. -/
theorem sup_exists_max {α ι : Type*} [Fintype ι] (A : Finset α) (hA : A.Nonempty) (f : ι → α → ℝ) {b : ℝ}
    (h : ∀ t : ι → α, (∀ i, t i ∈ A) → ∑ i, |f i (t i)| ≤ b) :
    ∃ E : ι → ℝ, (∀ i, 0 ≤ E i) ∧ ∑ i, E i ≤ b ∧ ∀ i, ∀ a ∈ A, |f i a| ≤ E i := by
  choose t ht hmax using fun i => exists_max_image A (fun a => |f i a|) hA
  exact ⟨fun i => |f i (t i)|, fun i => abs_nonneg _, h t ht, fun i a ha => hmax i a ha⟩

/-- The end of an initial segment of the times up to `T`. -/
theorem sup_lt_card_iff (p : ℕ → Prop) [DecidablePred p] (hp : ∀ s t, s ≤ t → p t → p s) {t : ℕ} (ht : t ≤ T) :
    t < ((range (T + 1)).filter p).card ↔ p t := by
  constructor
  · intro h
    by_contra h1
    have h2 : (range (T + 1)).filter p ⊆ range t := fun s hs => by
      rw [mem_range]
      by_contra h3
      exact h1 (hp t s (not_lt.1 h3) (mem_filter.1 hs).2)
    have h3 := card_le_card h2
    rw [card_range] at h3
    omega
  · intro h
    have h2 : range (t + 1) ⊆ (range (T + 1)).filter p := fun s hs => by
      rw [mem_range] at hs
      exact mem_filter.2 ⟨mem_range.2 (by omega), hp s t (by omega) h⟩
    have h3 := card_le_card h2
    rw [card_range] at h3
    omega

/-- Lemma 13 (`B:rep`) of the text, for the set `O_{t'}(y)`: for most `x` the set `N_t(x) ∩ O_{t'}(y)` has the
size that `D̃_t(x,·)` predicts, for all times `t, t' ≤ T`. -/
theorem sup_nbh {ε : ℝ} (h : NbhOk K ε P T) (y : Fin n) :
    ∃ E : Fin n → ℝ, (∀ x, 0 ≤ E x) ∧ ∑ x, E x ≤ ε * n ∧ ∀ x, ∀ t ≤ T, ∀ t' ≤ T,
      |((Nt P t x ∩ Ot P t' y).card : ℝ) / K.q n - (∑ k ∈ Ot P t' y, Dt K P t x k) / n| ≤ E x := by
  classical
  have hr : ∀ k, ∀ t' ≤ T, t' < ((range (T + 1)).filter fun s => k ∈ Ot P s y).card ↔ k ∈ Ot P t' y :=
    fun k t' ht' => sup_lt_card_iff (fun s => k ∈ Ot P s y) (fun s t hst hk => sup_Ot_anti P hst y hk) ht'
  obtain ⟨E, hE0, hE1, hE2⟩ := sup_exists_max (range (T + 1) ×ˢ range (T + 1))
    ⟨(0, 0), by simp⟩
    (fun (x : Fin n) (a : ℕ × ℕ) =>
      ((Nt P a.1 x ∩ Ot P a.2 y).card : ℝ) / K.q n - (∑ k ∈ Ot P a.2 y, Dt K P a.1 x k) / n)
    (b := ε * n) (by
      intro t ht
      have ht1 : ∀ x, (t x).1 ≤ T := fun x => Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (ht x)).1)
      have ht2 : ∀ x, (t x).2 ≤ T := fun x => Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (ht x)).2)
      have h1 := h (fun k => ((range (T + 1)).filter fun s => k ∈ Ot P s y).card) (fun _ _ => 1)
        (fun _ => monotone_const) (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun x => (t x).1) (fun x => (t x).2) ht1 ht2
      refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h1
      have e1 : (Nt P (t x).1 x).filter (fun k => (t x).2 < ((range (T + 1)).filter fun s => k ∈ Ot P s y).card) =
          Nt P (t x).1 x ∩ Ot P (t x).2 y := by
        ext k; rw [mem_filter, mem_inter, hr k _ (ht2 x)]
      have e2 : univ.filter (fun k => (t x).2 < ((range (T + 1)).filter fun s => k ∈ Ot P s y).card) =
          Ot P (t x).2 y := by
        ext k; rw [mem_filter, hr k _ (ht2 x)]; exact and_iff_right (mem_univ k)
      rw [e1, e2]
      simp only [mul_one, sum_const, nsmul_eq_mul])
  exact ⟨E, hE0, hE1, fun x t ht t' ht' => hE2 x (t, t')
    (mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le ht), mem_range.2 (Nat.lt_succ_of_le ht')⟩)⟩

/-- (F1) for a vertex that is not flagged at `s`, with bounds that do not depend on the time. -/
theorem sup_clean {Z : Str} {s : ℕ} {x : Fin n} (h : Clean K Z P s x) :
    ∃ E : Fin n → ℝ, (∀ y, 0 ≤ E y) ∧ ∑ y, E y ≤ Z.ξ * n ∧ ∀ y, ∀ t ≤ s,
      |((Nt P t x ∩ Ot P t y).card : ℝ) / K.q n - (∑ k ∈ Ot P t y, Dt K P t x k) / n| ≤ E y := by
  obtain ⟨E, hE0, hE1, hE2⟩ := sup_exists_max (range (s + 1)) ⟨0, by simp⟩
    (fun (y : Fin n) (t : ℕ) =>
      ((Nt P t x ∩ Ot P t y).card : ℝ) / K.q n - (∑ k ∈ Ot P t y, Dt K P t x k) / n)
    (b := Z.ξ * n) (fun t ht => h.f1 t fun y => Nat.lt_succ_iff.1 (mem_range.1 (ht y)))
  exact ⟨E, hE0, hE1, fun y t ht => hE2 y t (mem_range.2 (Nat.lt_succ_of_le ht))⟩

end TriangleGame
