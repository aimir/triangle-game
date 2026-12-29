module

public import TriangleGame.Board.SupLim

/-!
# `S` in terms of the kernels
-/

@[expose] public section

open Finset

namespace TriangleGame

theorem sup_St_eq {n : ℕ} (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) :
    St K P t x y = ((Nt P t x ∩ Ot P t y).card : ℝ) / K.q n + ((Nt P t y ∩ Ot P t x).card : ℝ) / K.q n := by
  unfold St Sc Nt Ot
  push_cast
  rw [add_div]

theorem sup_Sci_eq {n : ℕ} (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x y : Fin n) (i j : ℕ) :
    Sci K R P T x y i j = (∑ k, Dle K R P T i x k * Hi K R P T j y k) / n +
      (∑ k, Dle K R P T j y k * Hi K R P T i x k) / n := by
  unfold Sci
  rw [sum_add_distrib, add_div]

/-- Formula (5) (`cellS`) of `part2/finite.tex`, divided by `n`. -/
theorem sup_cellS' {n : ℕ} {K : Cst} {R : ℕ} {P : Course (Pr n)} {T : ℕ} (h : Basic K P T) (hR : 0 < R) {t : ℕ}
    (ht : t ≤ T) (x y : Fin n) :
    |(∑ k ∈ Ot P t y, Dt K P t x k) / n -
      (∑ k, Dle K R P T (cl K R P t x) x k * Hi K R P T (cl K R P t y) y k) / n| ≤
      2 * K.C₀ / R + K.C₀ * (6 * K.q n + 1) / n := by
  have hn := sup_n_pos x
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have h1 := sup_cellS h hR ht ht x y
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-- Formula (6) (`Srep`) of `part2/finite.tex`. -/
theorem srepOk (K : Cst) : ∃ C > 0, ∀ R > 0, ∀ ε > 0, ∃ ε' > 0, ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ),
    Basic K P T → NbhOk K ε' P T → SrepOk K R C ε P T := by
  have hC := sup_C₀_pos K
  refine ⟨4 * K.C₀, by positivity, fun R hR ε hε => ?_⟩
  obtain ⟨N₀, hN⟩ := sup_cell_small K (ε := ε / 4) (by positivity)
  refine ⟨ε / 4, by positivity, N₀, fun n hn P T hB hNbh => ?_⟩
  have hc := hN n hn
  choose E hE0 hE1 hE2 using fun y => sup_nbh hNbh y
  refine ⟨fun x y => E y x + E x y + ε / 2, fun x y => ?_, ?_, fun x y t ht hxy => ?_⟩
  · have := hE0 y x; have := hE0 x y; positivity
  · have h1 : ∑ x, ∑ y, E y x ≤ ∑ _y : Fin n, ε / 4 * n := by
      rw [sum_comm]; exact sum_le_sum fun y _ => hE1 y
    have h2 : ∑ x, ∑ y, E x y ≤ ∑ _y : Fin n, ε / 4 * n := sum_le_sum fun x _ => hE1 x
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2 ⊢
    nlinarith
  · have h1 := abs_le.1 (hE2 y x t ht t ht)
    have h2 := abs_le.1 (hE2 x y t ht t ht)
    have h3 := abs_le.1 (sup_cellS' hB hR ht x y)
    have h4 := abs_le.1 (sup_cellS' hB hR ht y x)
    have h5 : 4 * K.C₀ / R = 2 * K.C₀ / R + 2 * K.C₀ / R := by ring
    rw [sup_St_eq, sup_Sci_eq, abs_le, h5]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- The last two windows have at most `2 ν n q + 1` turns. -/
theorem sup_window {K : Cst} {Z : Str} {n T s0 : ℕ} (h : IsS0 K Z n T s0) :
    s0 ≤ T ∧ (T : ℝ) - s0 ≤ 2 * Z.ν * n * K.q n + 1 := by
  obtain ⟨w, h1, h2, rfl⟩ := h
  have hν := Z.ν_pos
  have h0 : (0 : ℝ) ≤ Z.ν * n * K.q n := by positivity
  have hck : ∀ v : ℕ, (v : ℝ) * (Z.ν * n * K.q n) ≤ Z.ck K n v ∧
      (Z.ck K n v : ℝ) ≤ v * (Z.ν * n * K.q n) + 1 := by
    intro v
    have e : (v : ℝ) * Z.ν * n * K.q n = v * (Z.ν * n * K.q n) := by ring
    have h3 : (0 : ℝ) ≤ v * (Z.ν * n * K.q n) := by positivity
    unfold Str.ck
    rw [e]
    exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one h3).le⟩
  have hmono : Z.ck K n (w - 1) ≤ Z.ck K n w := by
    unfold Str.ck
    refine Nat.ceil_le_ceil ?_
    gcongr
    exact Nat.sub_le w 1
  refine ⟨hmono.trans h1.le, ?_⟩
  have h3 : (T : ℝ) ≤ Z.ck K n (w + 1) := Nat.cast_le.2 h2
  have h4 := (hck (w + 1)).2
  have h5 := (hck (w - 1)).1
  have h6 : (w : ℝ) - 1 ≤ ((w - 1 : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : w ≤ w - 1 + 1)
  have h7 := mul_le_mul_of_nonneg_right h6 h0
  push_cast at h4
  linarith

/-- The first part of `S`, for one vertex `x`: up to `s0` this is (F1), and from `s0` on (F1) at `s0` and
Lemma 6(a). -/
theorem sup_part {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T s0 : ℕ} {x : Fin n} {C' ε : ℝ} {E : Fin n → ℝ}
    (h : Basic K P T) (hl : LastOk K Z C' ε P T s0 x)
    (hE : ∀ y, ∀ t ≤ s0,
      |((Nt P t x ∩ Ot P t y).card : ℝ) / K.q n - (∑ k ∈ Ot P t y, Dt K P t x k) / n| ≤ E y)
    (y : Fin n) {t : ℕ} (hst : s0 ≤ t) (ht : t ≤ T) :
    ((Nt P t x ∩ Ot P s0 y).card : ℝ) / K.q n ≤
      (∑ k ∈ Ot P t y, Dt K P t x k) / n + E y + ε + K.C₀ * om P s0 T y := by
  have hn := sup_n_pos x
  have hq := sup_q_pos K x.pos
  have h1 := (abs_le.1 (hE y s0 le_rfl)).2
  have h2 := hl.a y t (mem_Icc.2 ⟨hst, ht⟩)
  have h3 : ((Nt P t x ∩ Ot P s0 y).card : ℝ) ≤ (Nt P s0 x ∩ Ot P s0 y).card +
      ((Nt P t x \ Nt P s0 x) ∩ Ot P s0 y).card := by
    have : Nt P t x ∩ Ot P s0 y ⊆ (Nt P s0 x ∩ Ot P s0 y) ∪ ((Nt P t x \ Nt P s0 x) ∩ Ot P s0 y) := by
      intro k hk
      rw [mem_inter] at hk
      by_cases hk1 : k ∈ Nt P s0 x
      · exact mem_union_left _ (mem_inter.2 ⟨hk1, hk.2⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨mem_sdiff.2 ⟨hk.1, hk1⟩, hk.2⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have h4 : ((Nt P t x ∩ Ot P s0 y).card : ℝ) / K.q n ≤ ((Nt P s0 x ∩ Ot P s0 y).card : ℝ) / K.q n +
      (((Nt P t x \ Nt P s0 x) ∩ Ot P s0 y).card : ℝ) / K.q n := by
    rw [← add_div]; gcongr
  have h5 : (∑ k ∈ Ot P s0 y, Dt K P t x k) / n ≤ (∑ k ∈ Ot P t y, Dt K P t x k) / n + K.C₀ * om P s0 T y := by
    have h6 := sum_sdiff (f := fun k => Dt K P t x k) (sup_Ot_anti P hst y)
    have h7 : ∑ k ∈ Ot P s0 y \ Ot P t y, Dt K P t x k ≤ (Ot P s0 y \ Ot P T y).card * K.C₀ := by
      refine (sum_le_card_nsmul _ _ K.C₀ fun k _ => sup_Dt_le h.toBasic0 ht x k).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sup_C₀_pos K).le
      exact Nat.cast_le.2 (card_le_card (sdiff_subset_sdiff Subset.rfl (sup_Ot_anti P ht y)))
    have h8 : K.C₀ * om P s0 T y = (Ot P s0 y \ Ot P T y).card * K.C₀ / n := by unfold om; ring
    rw [h8, ← add_div, ← h6, add_comm]
    gcongr
  rw [sum_sub_distrib, sub_div] at h2
  linarith

/-- Lemma 7 (`l:sup`). -/
theorem supOk (K : Cst) : ∃ C > 0, ∀ (Z : Str) (C' : ℝ), ∀ ε > 0, ∃ ε' > 0, ∃ N₀, ∀ n ≥ N₀,
    ∀ (P : Course (Pr n)) (T s0 : ℕ), Basic K P T → NbhOk K ε' P T → IsS0 K Z n T s0 → ∀ x, Clean K Z P s0 x →
      LastOk K Z C' ε' P T s0 x → SupOk K Z C ε P T s0 x := by
  have hC := sup_C₀_pos K
  have hβ := K.β_gt
  refine ⟨24 * K.β * K.C₀, by positivity, fun Z C' ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := sup_cell_small K (ε := ε / 8) (by positivity)
  obtain ⟨N₂, hN₂⟩ := sup_log_small (ε := ε / 8) (by positivity)
  refine ⟨ε / 8, by positivity, max (max N₁ N₂) 5, fun n hn P T s0 hB hNbh hs0 x hx hl => ?_⟩
  have hc := hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hlog := hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hq2 := sup_q_sq_le K ((le_max_right _ _).trans hn)
  have hn0 := sup_n_pos x
  have hq := sup_q_pos K x.pos
  have hR : (0 : ℝ) < Z.R := Nat.cast_pos.2 Z.R_pos
  have hν := Z.ν_pos
  obtain ⟨hsT, hw⟩ := sup_window hs0
  obtain ⟨E₁, hE₁0, hE₁1, hE₁⟩ := sup_clean hx
  obtain ⟨E₂, hE₂0, hE₂1, hE₂⟩ := sup_nbh hNbh x
  have hom := sup_om_sum hB hsT
  have hCR : 2 * K.C₀ / Z.R + 2 * K.C₀ / Z.R ≤ 24 * K.β * K.C₀ / Z.R := by
    rw [← add_div]
    gcongr
    nlinarith
  refine ⟨fun y => E₁ y + E₂ y + K.C₀ * om P s0 T y + ε / 2, fun y => ?_, ?_, fun y t ht hxy => ?_⟩
  · have := hE₁0 y; have := hE₂0 y; have := sup_om_nonneg P s0 T y
    positivity
  · have h1 : ∑ y, om P s0 T y ≤ 24 * K.β * Z.ν * n + 6 * K.q n / n := by
      refine hom.trans ?_
      have h2 : 6 * (K.q n : ℝ) * ((T : ℝ) - s0) / n ≤ 6 * K.q n * (2 * Z.ν * n * K.q n + 1) / n := by gcongr
      refine h2.trans ?_
      have h3 : 6 * (K.q n : ℝ) * (2 * Z.ν * n * K.q n + 1) / n = 12 * Z.ν * (K.q n : ℝ) ^ 2 + 6 * K.q n / n := by
        field_simp
        ring
      have h4 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ 12 * Z.ν)
      rw [h3]
      linarith
    have h5 : K.C₀ * (6 * K.q n / n) ≤ ε / 8 := by
      refine le_trans ?_ hc
      rw [← mul_div_assoc]
      gcongr
      linarith
    have h6 := mul_le_mul_of_nonneg_left h1 hC.le
    have h7 : (1 : ℝ) ≤ n := by exact_mod_cast x.pos
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    nlinarith
  · have hc1 := (abs_le.1 (sup_cellS' hB Z.R_pos ht x y)).2
    have hc2 := (abs_le.1 (sup_cellS' hB Z.R_pos ht y x)).2
    have hom0 := mul_nonneg hC.le (sup_om_nonneg P s0 T y)
    rw [sup_Sci_eq]
    constructor
    · have h1 : ((Nt P t x ∩ Ot P t y).card : ℝ) / K.q n ≤
          (∑ k ∈ Ot P t y, Dt K P t x k) / n + E₁ y + ε / 8 + K.C₀ * om P s0 T y := by
        rcases le_total t s0 with h | h
        · linarith [(abs_le.1 (hE₁ y t h)).2]
        · refine le_trans ?_ (sup_part hB hl hE₁ y h ht)
          gcongr
          exact sup_Ot_anti P h y
      have h2 := (abs_le.1 (hE₂ y t ht t ht)).2
      rw [sup_St_eq]
      linarith
    · intro hst
      have h1 := sup_part hB hl hE₁ y hst ht
      have h2 := (abs_le.1 (hE₂ y s0 hsT t ht)).2
      have h3 : (∑ k ∈ Ot P t x, Dt K P s0 y k) / n ≤ (∑ k ∈ Ot P t x, Dt K P t y k) / n := by
        gcongr with k hk
        exact sup_Dt_mono hB.toBasic0 hst ht y k
      have h4 : ((Nt P s0 y ∩ Ou K P t x).card : ℝ) / K.q n ≤
          ((Nt P s0 y ∩ Ot P t x).card : ℝ) / K.q n + ε / 8 := by
        have h5 : ((Nt P s0 y ∩ Ou K P t x).card : ℝ) ≤ (Nt P s0 y ∩ Ot P t x).card +
            (Ou K P t x \ Ot P t x).card := by
          have : Nt P s0 y ∩ Ou K P t x ⊆ (Nt P s0 y ∩ Ot P t x) ∪ (Ou K P t x \ Ot P t x) := by
            intro k hk
            rw [mem_inter] at hk
            by_cases hk1 : k ∈ Ot P t x
            · exact mem_union_left _ (mem_inter.2 ⟨hk.1, hk1⟩)
            · exact mem_union_right _ (mem_sdiff.2 ⟨hk.2, hk1⟩)
          exact_mod_cast (card_le_card this).trans (card_union_le _ _)
        have h6 := hB.ou_card t ht x
        have h7 : 2 * (K.q n : ℝ) / Real.log n ^ 2 = 2 / Real.log n ^ 2 * K.q n := by ring
        have h8 := mul_le_mul_of_nonneg_right hlog hq.le
        rw [div_add' _ _ _ hq.ne']
        gcongr
        linarith
      unfold Sfr
      rw [add_div]
      linarith

end TriangleGame
