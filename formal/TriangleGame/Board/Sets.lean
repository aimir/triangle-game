module

public import TriangleGame.Board.Err
public import TriangleGame.Board.SetsRules
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 10 of the text, and the levels
-/

@[expose] public section

open Finset Filter

namespace TriangleGame

/-! ### Tests that do not depend on the time -/

/-- A test that does not change has no movement. -/
theorem sets_Vsum_const {n : ℕ} (B : Finset (Pr n)) (P : Course (Pr n)) (F : Test (Pr n))
    (hF : ∀ s e, F P (s + 1) e = F P s e) (t : ℕ) : Vsum B P F t ≤ 0 := by
  have := Vsum_le B P F t (fun _ => 0) (fun _ _ => le_rfl) (fun s _ e _ => by simp [hF])
  simpa using this

/-- The test `1[x ∈ e]`. -/
def setsAt {n : ℕ} (x : Fin n) : Test (Pr n) := fun _ _ e => if x ∈ e then 1 else 0

/-- The test `(1_X(x) 1_Y(y) + 1_X(y) 1_Y(x)) / 2` of the proof of Lemma 10(b). -/
noncomputable def setsXY {n : ℕ} (X Y : Finset (Fin n)) (e : Pr n) : ℝ :=
  Sym2.lift ⟨fun x y => (if x ∈ X ∧ y ∈ Y then 1 / 2 else 0) + if y ∈ X ∧ x ∈ Y then 1 / 2 else 0,
    fun _ _ => add_comm _ _⟩ e

theorem setsXY_nonneg {n : ℕ} (X Y : Finset (Fin n)) (e : Pr n) : 0 ≤ setsXY X Y e := by
  induction e using Sym2.ind with
  | _ x y =>
  simp only [setsXY, Sym2.lift_mk]
  split_ifs <;> norm_num

theorem setsXY_le {n : ℕ} (X Y : Finset (Fin n)) (e : Pr n) : setsXY X Y e ≤ 1 := by
  induction e using Sym2.ind with
  | _ x y =>
  simp only [setsXY, Sym2.lift_mk]
  split_ifs <;> norm_num

theorem sets_sum_XY {n : ℕ} {A : Finset (Pr n)} (hA : A ⊆ Erdos778.boardEdges n) (X Y : Finset (Fin n)) :
    ∑ e ∈ A, setsXY X Y e = (((X ×ˢ Y).filter fun p => s(p.1, p.2) ∈ A).card : ℝ) / 2 := by
  rw [← sets_sum_ordered hA (fun x y => if x ∈ X ∧ y ∈ Y then 1 / 2 else 0) _ fun x y => rfl]
  rw [card_filter, sum_product]
  push_cast
  rw [sum_div, ← sum_subset (subset_univ X)]
  · refine sum_congr rfl fun x hx => ?_
    rw [sum_div, ← sum_subset (subset_univ Y)]
    · refine sum_congr rfl fun y hy => ?_
      by_cases h : s(x, y) ∈ A <;> simp [hx, hy, h]
    · intro y _ hy
      simp [hy]
  · intro x _ hx
    simp [hx]

theorem sets_sum_XY_le {n : ℕ} {A : Finset (Pr n)} (hA : A ⊆ Erdos778.boardEdges n) (X Y : Finset (Fin n)) :
    ∑ e ∈ A, setsXY X Y e ≤ X.card * Y.card / 2 := by
  rw [sets_sum_XY hA]
  gcongr
  exact_mod_cast (card_filter_le _ _).trans_eq (card_product _ _)

/-! ### The family -/

theorem sets_weights (n : ℕ) : ∑ X : Finset (Fin n), (1 / ((n : ℝ) + 1)) ^ X.card ≤ 3 := by
  have h1 : ∑ X : Finset (Fin n), (1 / ((n : ℝ) + 1)) ^ X.card = (1 / ((n : ℝ) + 1) + 1) ^ n := by
    simpa using Fintype.sum_pow_mul_eq_add_pow (Fin n) (1 / ((n : ℝ) + 1)) 1
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [h1]
  calc (1 / ((n : ℝ) + 1) + 1) ^ n ≤ Real.exp (1 / ((n : ℝ) + 1)) ^ n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
    _ = Real.exp (n * (1 / ((n : ℝ) + 1))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := by
      rw [Real.exp_le_exp, mul_one_div, div_le_one h2]
      linarith
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

/-- The tests for Lemma 10: `1[x ∈ e]` for every `x`, and the tests for the pairs `(X, Y)`. -/
noncomputable def setsFam (n : ℕ) : TestFam n where
  ι := Fin n ⊕ (Finset (Fin n) × Finset (Fin n))
  F := Sum.elim setsAt fun p _ _ e => setsXY p.1 p.2 e
  w := Sum.elim (fun _ => 1 / (2 * ((n : ℝ) + 1))) fun p => (1 / ((n : ℝ) + 1)) ^ (p.1.card + p.2.card) / 18
  w_pos := by rintro (x | p) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity
  w_sum := by
    have h1 := sets_weights n
    have h0 : 0 ≤ ∑ X : Finset (Fin n), (1 / ((n : ℝ) + 1)) ^ X.card := sum_nonneg fun X _ => by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : (n : ℝ) * (1 / (2 * ((n : ℝ) + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fintype.sum_prod_type, pow_add]
    simp only [← sum_div, ← mul_sum, ← sum_mul]
    nlinarith
  bdd := by
    rintro (x | p) P t e <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · unfold setsAt
      split_ifs <;> simp
    · rw [abs_of_nonneg (setsXY_nonneg _ _ _)]
      exact setsXY_le _ _ _
  adapted := by rintro (x | p) P P' t _ <;> rfl

/-- (`B:C1`) for a test `F ≥ 0` that does not depend on the time: `D` is the sum over the plays, `E` the sum over
the free claims. -/
theorem sets_cal_const {n T : ℕ} {K : Cst} {P : Course (Pr n)} (hL : Legal (Erdos778.boardEdges n) P T)
    {F : Test (Pr n)} {G : Pr n → ℝ} (hF : ∀ s e, F P s e = G e) (hG : ∀ e, 0 ≤ G e) {w : ℝ} (hw : 0 < w)
    (h : Calib (jn n) n (K.q n) K.C₀ (w / 100) (Erdos778.boardEdges n) P F T) {D E : ℝ}
    (hD : D = ∑ s ∈ range T, ((P s).free.card : ℝ) * G (P s).m)
    (hE : E = ∑ e ∈ (range T).biUnion fun s => (P s).free, G e) :
    D ≤ E + (jn n : ℝ) ^ 2 * K.q n * (Real.log 200 + Real.log (1 / w)) + 24 / jn n * (E + D) := by
  rw [sets_sum_free hL le_rfl] at hE
  have hA : Asum P F T = E + D := by
    rw [hD, hE, Asum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [hF, abs_of_nonneg (hG _)]
  have hV := sets_Vsum_const (Erdos778.boardEdges n) P F (fun s e => by rw [hF, hF]) T
  have h1 := h.c1
  simp only [hF] at h1
  rw [sum_sub_distrib, ← hE, ← hD, errF, sets_log_weight hw, hA] at h1
  have h2 := (abs_le.1 h1).1
  have h3 := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2 * jn n * K.q n by positivity) hV
  linarith

theorem sets_log_succ : ∀ᶠ n : ℕ in atTop, Real.log (2 * ((n : ℝ) + 1)) ≤ 2 * Real.log n := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 * Real.log n = Real.log ((n : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
  rw [h2]
  exact Real.log_le_log (by positivity) (by nlinarith)

/-- The sum of the `f_t` over the plays at `x`. -/
theorem sets_due (K : Cst) : ∀ᶠ n : ℕ in atTop, ∀ (P : Course (Pr n)) (T : ℕ), Core K P T →
    (setsFam n).Cal K P T → ∀ x,
    ∑ s ∈ range T, (if x ∈ (P s).m then ((P s).free.card : ℝ) else 0) ≤ 11 / 10 * n := by
  filter_upwards [sets_err_row K 2 (show (0 : ℝ) < 1 / 100 by norm_num),
    sets_div_jn_le 24 (show (0 : ℝ) < 1 / 100 by norm_num), sets_log_succ,
    sets_log_tendsto.eventually_ge_atTop 1] with n h1 h2 h3 h4 P T hC hcal x
  have hL := sets_core_legal hC
  have hw : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  set D := ∑ s ∈ range T, (if x ∈ (P s).m then ((P s).free.card : ℝ) else 0) with hD
  have h5 : ∑ e ∈ (range T).biUnion fun s => (P s).free, (if x ∈ e then (1 : ℝ) else 0) ≤ n := by
    rw [sets_sum_free hL le_rfl]
    exact sets_sum_free_at hL le_rfl x
  have h6 : (0 : ℝ) ≤ ∑ e ∈ (range T).biUnion fun s => (P s).free, (if x ∈ e then (1 : ℝ) else 0) :=
    sum_nonneg fun e _ => by split_ifs <;> norm_num
  have h7 : (0 : ℝ) ≤ D := sum_nonneg fun e _ => by split_ifs <;> positivity
  have h8 := sets_cal_const (D := D) hL (F := setsAt x) (G := fun e => if x ∈ e then 1 else 0) (fun _ _ => rfl)
    (fun e => by split_ifs <;> norm_num) hw (hcal (Sum.inl x) T le_rfl)
    (by rw [hD]; exact sum_congr rfl fun s _ => by split_ifs <;> simp) rfl
  have h9 := h1 (Real.log (1 / (1 / (2 * ((n : ℝ) + 1))))) (by
    rw [one_div_one_div]
    refine h3.trans ?_
    gcongr
    exact le_self_pow₀ h4 (by norm_num))
  have h10 := mul_le_mul_of_nonneg_right h2 (add_nonneg h6 h7)
  linarith

/-- Lemma 10(b). -/
theorem sets_edges (K : Cst) : ∀ᶠ n : ℕ in atTop, ∀ (P : Course (Pr n)) (T : ℕ), Core K P T →
    (setsFam n).Cal K P T → ∀ X Y : Finset (Fin n),
    (((X ×ˢ Y).filter fun p => s(p.1, p.2) ∈ redAt P T).card : ℝ) ≤
      2 / (K.η * K.q n) * X.card * Y.card + (X.card + Y.card) * Real.log n ^ 2 := by
  have hη := K.η_pos
  filter_upwards [sets_jn_sq_le (show 0 < K.η / 12 by positivity),
    sets_div_jn_le 24 (show (0 : ℝ) < 1 / 10 by norm_num), sets_log_succ,
    sets_log_tendsto.eventually_ge_atTop (Real.log 3600), eventually_gt_atTop 0] with
    n h1 h2 h3 h4 hn P T hC hcal X Y
  have hL := sets_core_legal hC
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast sets_q_pos K hn
  have h3600 := Real.log_pos (show (1 : ℝ) < 3600 by norm_num)
  have hlog : 0 < Real.log n := h3600.trans_le h4
  obtain rfl | hX := X.eq_empty_or_nonempty
  · simp only [empty_product, filter_empty, card_empty, Nat.cast_zero]
    positivity
  obtain rfl | hY := Y.eq_empty_or_nonempty
  · simp only [product_empty, filter_empty, card_empty, Nat.cast_zero]
    positivity
  have hX1 : (1 : ℝ) ≤ X.card := by exact_mod_cast hX.card_pos
  have hY1 : (1 : ℝ) ≤ Y.card := by exact_mod_cast hY.card_pos
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hw : (0 : ℝ) < (1 / ((n : ℝ) + 1)) ^ (X.card + Y.card) / 18 := by positivity
  set e := (((X ×ˢ Y).filter fun p => s(p.1, p.2) ∈ redAt P T).card : ℝ) with he
  set D := ∑ s ∈ range T, ((P s).free.card : ℝ) * setsXY X Y (P s).m with hD
  set E := ∑ e ∈ (range T).biUnion fun s => (P s).free, setsXY X Y e with hE
  have hE1 : E ≤ X.card * Y.card / 2 := sets_sum_XY_le (sets_frees_sub hL le_rfl) X Y
  have hE0 : 0 ≤ E := sum_nonneg fun e _ => setsXY_nonneg X Y e
  have hD0 : 0 ≤ D := sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (setsXY_nonneg X Y _)
  -- the plays
  have hD1 : K.η * K.q n * (e / 2) ≤ D := by
    rw [he, ← sets_sum_XY (sets_redAt_sub hL le_rfl), sets_sum_red hL le_rfl, mul_sum]
    exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (sets_free_ge hC (mem_range.1 hs))
      (setsXY_nonneg X Y _)
  have h8 := sets_cal_const hL (F := fun _ _ e => setsXY X Y e) (fun _ _ => rfl)
    (setsXY_nonneg X Y) hw (hcal (Sum.inr (X, Y)) T le_rfl) hD hE
  -- the logarithm of the number of the tests
  have h9 : Real.log 200 + Real.log (1 / ((1 / ((n : ℝ) + 1)) ^ (X.card + Y.card) / 18)) ≤
      3 * (X.card + Y.card) * Real.log n := by
    have h10 : 200 * (1 / ((1 / ((n : ℝ) + 1)) ^ (X.card + Y.card) / 18)) =
        3600 * ((n : ℝ) + 1) ^ (X.card + Y.card) := by
      rw [one_div_pow]
      field_simp
      norm_num
    rw [← Real.log_mul (by norm_num) (by positivity), h10, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    have h11 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n :=
      (Real.log_le_log hn1 (by linarith)).trans h3
    push_cast
    have h12 := mul_le_mul_of_nonneg_left h11 (show (0 : ℝ) ≤ X.card + Y.card by positivity)
    nlinarith
  have h13 : (jn n : ℝ) ^ 2 * K.q n * (Real.log 200 +
      Real.log (1 / ((1 / ((n : ℝ) + 1)) ^ (X.card + Y.card) / 18))) ≤
      K.η * K.q n * ((X.card + Y.card) * Real.log n ^ 2) / 4 := by
    calc _ ≤ (jn n : ℝ) ^ 2 * K.q n * (3 * (X.card + Y.card) * Real.log n) :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
      _ ≤ K.η / 12 * Real.log n * K.q n * (3 * (X.card + Y.card) * Real.log n) := by gcongr
      _ = _ := by ring
  have h14 := mul_le_mul_of_nonneg_right h2 (add_nonneg hE0 hD0)
  have h15 : D ≤ X.card * Y.card + K.η * K.q n * ((X.card + Y.card) * Real.log n ^ 2) / 2 := by
    have : 0 ≤ K.η * K.q n * ((X.card + Y.card) * Real.log n ^ 2) := by positivity
    linarith
  have h16 := hD1.trans h15
  have h17 : 0 < K.η * K.q n := by positivity
  have h18 : 2 / (K.η * K.q n) * X.card * Y.card + (X.card + Y.card) * Real.log n ^ 2 =
      (X.card * Y.card + K.η * K.q n * ((X.card + Y.card) * Real.log n ^ 2) / 2) * 2 / (K.η * K.q n) := by
    field_simp
  rw [h18, le_div_iff₀ h17]
  linarith

/-- Lemma 10(a): the degrees. -/
theorem sets_deg {n T : ℕ} {K : Cst} {P : Course (Pr n)} (h : Core K P T) {x : Fin n}
    (hd : ∑ s ∈ range T, (if x ∈ (P s).m then ((P s).free.card : ℝ) else 0) ≤ 11 / 10 * n) {t : ℕ} (ht : t ≤ T) :
    ((Nt P t x).card : ℝ) ≤ K.Λ * K.q n := by
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast sets_q_pos K (zero_lt_one.trans (sets_core_pos h))
  have hη := K.η_pos
  have hβ := sets_β_pos K
  have h0 : ((Nt P t x).card : ℝ) ≤ (Nt P T x).card := by exact_mod_cast card_le_card (sets_Nt_mono ht x)
  have h1 : K.η * K.q n * (Nt P T x).card ≤ 11 / 10 * n := by
    rw [sets_card_Nt_eq (sets_core_legal h) le_rfl, mul_sum]
    refine (sum_le_sum fun s hs => ?_).trans hd
    split_ifs
    · simpa using sets_free_ge h (mem_range.1 hs)
    · simp
  have h2 := sets_q_sq_ge K n
  have h3 : K.Λ * K.q n = 2 * (K.q n : ℝ) ^ 2 / K.β / (K.η * K.q n) := by
    unfold Cst.Λ Cst.C₀
    field_simp
  refine h0.trans ?_
  rw [h3, le_div_iff₀ (mul_pos hη hq), le_div_iff₀ hβ]
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Lemma 10 (`B:sets`). -/
theorem basic0 (K : Cst) : ∃ fam : ∀ n, TestFam n, ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ),
    Core K P T → (fam n).Cal K P T → Basic0 K P T := by
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 ((sets_due K).and (sets_edges K))
  refine ⟨setsFam, N₀, fun n hn P T hC hcal => ?_⟩
  have hd := (hN n hn).1 P T hC hcal
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans (sets_core_pos hC)
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast sets_q_pos K (zero_lt_one.trans (sets_core_pos hC))
  have hdeg : ∀ t ≤ T, ∀ x, ((Nt P t x).card : ℝ) ≤ K.Λ * K.q n := fun t ht x => sets_deg hC (hd x) ht
  exact
  { toCore := hC
    legal := sets_core_legal hC
    turns := sets_turns hC
    turns' := sets_turns' (sets_core_legal hC)
    deg := hdeg
    clk_nonneg := fun t _ x => sets_clk_nonneg K P t x
    clk_le := by
      intro t ht x
      have h1 : (t : ℝ) / (n * K.q n) ≤ K.C₀ := by
        rw [div_le_iff₀ (mul_pos hn0 hq), ← mul_assoc]
        exact (Nat.cast_le.2 ht).trans (sets_turns hC)
      have h2 : ((Nt P t x).card : ℝ) / K.q n ≤ 2 * K.C₀ := (div_le_iff₀ hq).2 (hdeg t ht x)
      have h3 : ((n : ℝ) - 1 - (Ot P t x).card) / n ≤ 1 := by
        rw [div_le_one hn0]
        linarith [(Nat.cast_nonneg (Ot P t x).card : (0 : ℝ) ≤ _)]
      unfold clk Cst.T₁
      linarith
    due := hd
    hyp := fun t ht x y => sets_hyp (hC.small t ht)
    free_ge := fun t ht => sets_free_ge hC ht
    gs_pos := fun t ht => sets_gs_pos hC ht
    gs_le := fun t ht => sets_gs_le hC ht
    free_eq := fun t ht x y => sets_free_eq hC ht
    edges := by
      intro t ht X Y
      refine le_trans ?_ ((hN n hn).2 P T hC hcal X Y)
      exact_mod_cast card_le_card (monotone_filter_right _ fun p _ hp => sets_redAt_mono ht hp) }

/-- The tests for (`B:lev`). -/
noncomputable def setsLevFam (n : ℕ) : TestFam n where
  ι := Fin n
  F := setsAt
  w := fun _ => 1 / (2 * ((n : ℝ) + 1))
  w_pos := fun _ => by positivity
  w_sum := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  bdd := fun x P t e => by
    unfold setsAt
    split_ifs <;> simp
  adapted := fun _ _ _ _ _ => rfl

/-- Formula (17) (`B:lev`). -/
theorem levOk (K : Cst) : ∃ fam : ∀ n, TestFam n, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ),
    Basic0 K P T → (fam n).Cal K P T → LevOk K ε P T := by
  refine ⟨setsLevFam, fun ε hε => ?_⟩
  obtain ⟨N₀, hN⟩ := cal_row K 2 hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (sets_log_succ.and (sets_log_tendsto.eventually_ge_atTop 1))
  refine ⟨max N₀ N₁, fun n hn P T hB hcal x t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hN₁ n (le_of_max_le_right hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans (sets_core_pos hB.toCore)
  have h3 := (hN n (le_of_max_le_left hn) P T hB (setsAt x) (1 / (2 * ((n : ℝ) + 1))) (by positivity)
    (fun s e => (setsLevFam n).bdd x P s e) x (fun s e he => ite_eq_right he)
    (by
      rw [one_div_one_div]
      refine h1.trans ?_
      gcongr
      exact le_self_pow₀ h2 (by norm_num)) t ht
    ((sets_Vsum_const _ P _ (fun _ _ => rfl) t).trans (by positivity)) (hcal x t ht)).2
  rw [sum_sub_distrib, ← mul_sum] at h3
  have h4 : ∑ y, Dt K P t x y = ∑ s ∈ range t, gs K P s * ∑ e ∈ (P s).free, setsAt x P s e :=
    sets_sum_Dt K P t x
  have h5 : ((Nt P t x).card : ℝ) = ∑ s ∈ range t, setsAt x P s (P s).m := sets_card_Nt_eq hB.legal ht x
  rw [← h4, ← h5, abs_sub_comm] at h3
  have h6 : lam K P t x - (∑ y, Dt K P t x y) / n =
      ((n : ℝ) / K.q n * (Nt P t x).card - ∑ y, Dt K P t x y) / n := by
    unfold lam
    field_simp
  rw [h6, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  exact h3

end TriangleGame
