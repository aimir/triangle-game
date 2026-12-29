module

public import TriangleGame.Board.Core
public import TriangleGame.Board.PosBasic
public import TriangleGame.Board.ErrLim

/-!
# The error of the calibration theorem for bulk tests and for row tests

This is the paragraph "Use" after the calibration theorem of the text.
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- `|X_F|` of (`B:C1`) and of (`B:C2`) are at most `b`. -/
def CalLe {n : ℕ} (K : Cst) (P : Course (Pr n)) (F : Test (Pr n)) (t : ℕ) (b : ℝ) : Prop :=
  |∑ s ∈ range t, (∑ e ∈ (P s).free, F P s e - (P s).free.card * F P s (P s).m)| ≤ b ∧
  |∑ s ∈ range t, (gs K P s * ∑ e ∈ (P s).free, F P s e - (n : ℝ) / K.q n * F P s (P s).m)| ≤ b

/-- The two bounds of the calibration theorem, as one bound. -/
theorem sets_calLe {n : ℕ} {K : Cst} {P : Course (Pr n)} {F : Test (Pr n)} {t : ℕ} {w b : ℝ}
    (h : Calib (jn n) n (K.q n) K.C₀ w (Erdos778.boardEdges n) P F t)
    (hb : max 1 K.C₀ * errF (jn n) (K.q n) w (Erdos778.boardEdges n) P F t ≤ b) : CalLe K P F t b := by
  have h0 := (abs_nonneg _).trans h.c1
  constructor
  · refine h.c1.trans (le_trans ?_ hb)
    exact le_mul_of_one_le_left h0 (le_max_left _ _)
  · exact h.c2.trans (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0) hb)

/-- `A_F ≤ n²` for every test. -/
theorem sets_Asum_bulk {n T t : ℕ} {P : Course (Pr n)} (hL : Legal (Erdos778.boardEdges n) P T)
    (F : Test (Pr n)) (hF : ∀ s e, |F P s e| ≤ 1) (ht : t ≤ T) : Asum P F t ≤ (n : ℝ) ^ 2 := by
  have h1 : Asum P F t ≤ ∑ s ∈ range t, 2 * ((P s).free.card : ℝ) := by
    refine sum_le_sum fun s _ => ?_
    have h2 : ∑ e ∈ (P s).free, |F P s e| ≤ (P s).free.card := by
      simpa using sum_le_card_nsmul (P s).free (fun e => |F P s e|) 1 fun e _ => hF s e
    have h3 : ((P s).free.card : ℝ) * |F P s (P s).m| ≤ (P s).free.card :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (hF s _)
    linarith
  rw [← mul_sum] at h1
  linarith [sets_sum_card_free hL ht]

/-- `A_F ≤ n + due` for a row test at `x`. -/
theorem sets_Asum_row {n T t : ℕ} {P : Course (Pr n)} (hL : Legal (Erdos778.boardEdges n) P T)
    (F : Test (Pr n)) (hF : ∀ s e, |F P s e| ≤ 1) (x : Fin n) (hx : ∀ s e, x ∉ e → F P s e = 0) (ht : t ≤ T) :
    Asum P F t ≤ n + ∑ s ∈ range T, (if x ∈ (P s).m then ((P s).free.card : ℝ) else 0) := by
  have h0 : ∀ s e, |F P s e| ≤ if x ∈ e then 1 else 0 := by
    intro s e
    split_ifs with h
    · exact hF s e
    · simp [hx s e h]
  have h1 : Asum P F t ≤ ∑ s ∈ range t, ((∑ e ∈ (P s).free, if x ∈ e then (1 : ℝ) else 0) +
      if x ∈ (P s).m then ((P s).free.card : ℝ) else 0) := by
    refine sum_le_sum fun s _ => add_le_add (sum_le_sum fun e _ => h0 s e) ?_
    refine (mul_le_mul_of_nonneg_left (h0 s (P s).m) (Nat.cast_nonneg _)).trans_eq ?_
    split_ifs <;> simp
  rw [sum_add_distrib] at h1
  refine h1.trans (add_le_add (sets_sum_free_at hL ht x) ?_)
  exact sum_le_sum_of_subset_of_nonneg (range_mono ht) fun s _ _ => by split_ifs <;> positivity

/-- Bulk tests. -/
theorem cal_bulk (K : Cst) (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ),
    Basic0 K P T → ∀ (F : Test (Pr n)) (w : ℝ), 0 < w → (∀ s e, |F P s e| ≤ 1) →
    Real.log (1 / w) ≤ A * n * Real.log n → ∀ t ≤ T,
    Vsum (Erdos778.boardEdges n) P F t ≤ A * n * K.q n / Real.log n ^ 2 →
    Calib (jn n) n (K.q n) K.C₀ (w / 100) (Erdos778.boardEdges n) P F t → CalLe K P F t (ε * n ^ 2) := by
  have hm : (0 : ℝ) < max 1 K.C₀ := lt_max_of_lt_left one_pos
  have hε' : 0 < ε / (3 * max 1 K.C₀) := by positivity
  obtain ⟨N₀, hN⟩ := Filter.eventually_atTop.1
    ((sets_err_bulk K A hε').and ((sets_mov_bulk K A hε').and (sets_div_jn_le 24 hε')))
  refine ⟨N₀, fun n hn P T hB F w hw hF hl t ht hV hC => sets_calLe hC ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  have h4 := mul_le_mul h3 (sets_Asum_bulk hB.legal F hF ht)
    (sum_nonneg fun s _ => by positivity) hε'.le
  have h5 := h1 _ hl
  have h6 := h2 _ hV
  rw [errF, sets_log_weight hw, ← le_div_iff₀' hm]
  refine (add_le_add (add_le_add h5 h4) h6).trans_eq ?_
  field_simp
  ring

/-- Row tests: `F` vanishes outside the pairs at one vertex `x`. -/
theorem cal_row (K : Cst) (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ),
    Basic0 K P T → ∀ (F : Test (Pr n)) (w : ℝ), 0 < w → (∀ s e, |F P s e| ≤ 1) → ∀ x : Fin n,
    (∀ s e, x ∉ e → F P s e = 0) → Real.log (1 / w) ≤ A * Real.log n ^ 3 → ∀ t ≤ T,
    Vsum (Erdos778.boardEdges n) P F t ≤ A * (n : ℝ) ^ (0.43 : ℝ) →
    Calib (jn n) n (K.q n) K.C₀ (w / 100) (Erdos778.boardEdges n) P F t → CalLe K P F t (ε * n) := by
  have hm : (0 : ℝ) < max 1 K.C₀ := lt_max_of_lt_left one_pos
  have hε' : 0 < ε / (5 * max 1 K.C₀) := by positivity
  obtain ⟨N₀, hN⟩ := Filter.eventually_atTop.1
    ((sets_err_row K A hε').and ((sets_mov_row K A hε').and (sets_div_jn_le 24 hε')))
  refine ⟨N₀, fun n hn P T hB F w hw hF x hx hl t ht hV hC => sets_calLe hC ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  have hA : Asum P F t ≤ 3 * n := by
    have := sets_Asum_row hB.legal F hF x hx ht
    linarith [hB.due x, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h4 := mul_le_mul h3 hA (sum_nonneg fun s _ => by positivity) hε'.le
  have h5 := h1 _ hl
  have h6 := h2 _ hV
  rw [errF, sets_log_weight hw, ← le_div_iff₀' hm]
  refine (add_le_add (add_le_add h5 h4) h6).trans_eq ?_
  field_simp
  ring

end TriangleGame
