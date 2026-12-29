module

public import TriangleGame.Board.LastA
public import TriangleGame.Board.LastB
public import TriangleGame.Board.LastC
public import TriangleGame.Board.LastD

/-!
# The last two windows of one row

Here the tests of the parts (a)-(d) are put into one family. The parts are proved in `LastA`, `LastB`, `LastC`, `LastD`.
-/

@[expose] public section

open Finset Filter

namespace TriangleGame

/-- The five kinds of tests. -/
noncomputable def lastFn (K : Cst) (Z : Str) {n : ℕ} (a : Fin 5) (s0 : ℕ) (x y : Fin n) (J : Fin Z.M) (i : ℕ) :
    Course (Pr n) → ℕ → Fin n → ℝ :=
  match a with
  | 0 => lastF1 s0 y
  | 1 => lastF2 K Z s0 x J i
  | 2 => lastF3 K Z s0 x J i
  | 3 => lastF4 K Z s0 x J i
  | 4 => lastF5 K Z s0 x J

theorem lastFn_abs_le (K : Cst) (Z : Str) {n : ℕ} (a : Fin 5) (s0 : ℕ) (x y : Fin n) (J : Fin Z.M) (i : ℕ)
    (P : Course (Pr n)) (t : ℕ) (k : Fin n) : |lastFn K Z a s0 x y J i P t k| ≤ 1 := by
  fin_cases a
  exacts [lastF1_abs_le s0 y P t k, lastF2_abs_le J i P t k, lastF3_abs_le J i P t k, lastF4_abs_le J i P t k,
    lastF5_abs_le J P t k]

theorem lastFn_congr (K : Cst) (Z : Str) {n : ℕ} (a : Fin 5) (s0 : ℕ) (x y : Fin n) (J : Fin Z.M) (i : ℕ)
    (P P' : Course (Pr n)) (t : ℕ) (hs : s0 ≤ t) (h : ∀ s < t, P s = P' s) :
    lastFn K Z a s0 x y J i P t = lastFn K Z a s0 x y J i P' t := by
  fin_cases a
  exacts [lastF1_congr P P' t hs h, lastF2_congr P P' t hs h, lastF3_congr P P' t hs h, lastF4_congr P P' t hs h,
    lastF5_congr P P' t hs h]

/-- The indices of the tests: the kind, `s0`, `x`, `y`, the number of a class, a cell. -/
abbrev LastIx (K : Cst) (Z : Str) (n : ℕ) : Type :=
  Fin 5 × Fin (n ^ 2 + 1) × Fin n × Fin n × Fin Z.M × Fin (Z.N K + 1)

/-- All tests for Lemma 6. -/
noncomputable def lastFam (K : Cst) (Z : Str) (n : ℕ) : TestFam n :=
  lastFamOf (LastIx K Z n)
    (fun i => lastTest i.2.1 i.2.2.1 (lastFn K Z i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2))
    (fun _ => lastTest_abs_le (lastFn_abs_le K Z _ _ _ _ _ _)) fun _ => lastTest_adapted (lastFn_congr K Z _ _ _ _ _ _)

/-- The number of the tests is polynomial in `n`. -/
theorem last_card (K : Cst) (Z : Str) : ∀ᶠ n : ℕ in atTop,
    Real.log (Fintype.card (LastIx K Z n)) ≤ Real.log n ^ 3 := by
  filter_upwards [last_log_ge 3, eventually_ge_atTop (10 * (Z.M * (Z.N K + 1))), eventually_ge_atTop 1]
    with n h1 h2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : Fintype.card (LastIx K Z n) ≤ n ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc 5 * ((n ^ 2 + 1) * (n * (n * (Z.M * (Z.N K + 1)))))
        ≤ 5 * ((n ^ 2 + n ^ 2) * (n * (n * (Z.M * (Z.N K + 1))))) := by
          gcongr
          exact Nat.one_le_pow _ _ hn
      _ = n ^ 4 * (10 * (Z.M * (Z.N K + 1))) := by ring
      _ ≤ n ^ 4 * n := by gcongr
      _ = n ^ 5 := by ring
  have h4 : 0 < Fintype.card (LastIx K Z n) := by
    have := Z.M_pos
    simp only [Fintype.card_prod, Fintype.card_fin]
    positivity
  calc Real.log (Fintype.card (LastIx K Z n)) ≤ Real.log ((n : ℝ) ^ 5) :=
        Real.log_le_log (by exact_mod_cast h4) (by exact_mod_cast h3)
    _ = 5 * Real.log n := by rw [Real.log_pow]; norm_num
    _ ≤ Real.log n ^ 2 * Real.log n := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    _ = _ := by ring

/-- The error terms of all tests are small. -/
theorem last_calLe (K : Cst) (Z : Str) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    ∀ (P : Course (Pr n)) (T : ℕ), Basic K P T → (lastFam K Z n).Cal K P T → ∀ (a : Fin 5) (s0 : ℕ) (x y : Fin n)
      (J : Fin Z.M) (i : ℕ), s0 ≤ T → i ≤ Z.N K → ∀ t ≤ T,
        CalLe K P (lastTest s0 x (lastFn K Z a s0 x y J i)) t (δ * n) := by
  have hΛ := last_Λ_pos K
  have hB0 := last_B_pos K
  set A : ℝ := (3 + K.Λ + K.B) + (1 + 1 / K.Λ) with hA
  have hA1 : 1 ≤ A := by
    have : 0 < 1 / K.Λ := by positivity
    linarith
  filter_upwards [eventually_atTop.2 (cal_row K A hδ), last_card K Z,
    last_move K (A := 3 + K.Λ + K.B) (c := 1 + 1 / K.Λ) (by positivity) (by positivity), last_log_ge 0,
    eventually_ge_atTop 9] with n h1 h2 h3 h4 hn P T hB hcal a s0 x y J i hs0 hi t ht
  have hn0 : 0 < n := by omega
  have hq := last_q_pos K hn0
  have hΘ : 0 ≤ Θn n := pow_nonneg h4 5
  let ix : LastIx K Z n := (a, ⟨s0, Nat.lt_succ_of_le (hs0.trans hB.turns')⟩, x, y, J, ⟨i, Nat.lt_succ_of_le hi⟩)
  have h5 : (0 : ℝ) < Fintype.card (LastIx K Z n) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨ix⟩
  refine h1 P T hB.toBasic0 _ (1 / Fintype.card (LastIx K Z n)) (by positivity)
    (lastTest_abs_le (lastFn_abs_le K Z a s0 x y J i) P) x (fun s e => lastTest_zero s e) ?_ t ht ?_ (hcal ix t ht)
  · rw [one_div_one_div]
    refine h2.trans ?_
    have : 0 ≤ Real.log n ^ 3 := pow_nonneg h4 3
    nlinarith
  · refine le_trans ?_ h3
    have h6 : 0 ≤ Θn n / K.q n * (n / elln n) := by positivity
    have h7 : 0 ≤ 1 / K.Λ * (Θn n / K.q n * (n / elln n)) := by positivity
    have h8 : (1 + 1 / K.Λ) * (Θn n / K.q n) * (n / elln n) =
        Θn n / K.q n * (n / elln n) + 1 / K.Λ * (Θn n / K.q n * (n / elln n)) := by ring
    rw [h8]
    fin_cases a
    · have := lastF1_Vsum hB s0 x y ht
      exact this.trans (by linarith)
    · have := lastF2_Vsum hB s0 x J i ht
      exact this.trans (by linarith)
    · have := lastF3_Vsum hB hn0 s0 x J i ht
      exact this.trans (by linarith)
    · have := lastF4_Vsum hB hn0 s0 x J i ht
      rw [mul_assoc] at this
      exact this.trans (by linarith)
    · have := lastF5_Vsum hB hn hs0 x J ht
      rw [mul_assoc] at this
      exact this.trans (by linarith)

/-- The small terms in (c) and (d). -/
theorem last_small (K : Cst) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    2 * K.β * (2 * K.Λ / Real.log n ^ 2) ≤ ε ∧ K.B ^ 2 * K.q n / n ≤ ε := by
  have hΛ := last_Λ_pos K
  have hβ := last_β_pos K
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [last_log_ge 1, last_log_ge (4 * K.β * K.Λ / ε), hs.eventually_ge_atTop (K.B ^ 2 * (2 * K.β) / ε),
    eventually_ge_atTop 9] with n h1 h2 h3 hn
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hq := last_q_pos K hn0
  rw [div_le_iff₀ hε] at h2 h3
  constructor
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.log n * ε)]
  · rw [div_le_iff₀ hn']
    have h4 := last_q_sq K hn0
    have h5 := last_βn_le K hn
    have h6 := last_q_ge K n
    have h7 : K.B ^ 2 * K.βn n ≤ K.q n * ε := by
      calc _ ≤ K.B ^ 2 * (2 * K.β) := by gcongr
        _ ≤ _ := h3
        _ ≤ _ := by gcongr
    refine le_of_mul_le_mul_right ?_ hq
    calc K.B ^ 2 * K.q n * K.q n = K.B ^ 2 * K.βn n * n := by rw [mul_assoc, h4]; ring
      _ ≤ K.q n * ε * n := by gcongr
      _ = _ := by ring

/-- Lemma 6 (`l:last`) of `part2/finite.tex`. -/
theorem lastOk (K : Cst) : ∃ C > 0, ∀ Z : Str, ∃ fam : ∀ n, TestFam n, ∀ ε > 0, ∃ ε' > 0, ∃ N₀, ∀ n ≥ N₀,
    ∀ (P : Course (Pr n)) (T s0 : ℕ), Basic K P T → NbhOk K ε' P T → FastOk K Z P T → (fam n).Cal K P T →
      IsS0 K Z n T s0 → ∀ x, (Ot P T x).Nonempty → Clean K Z P s0 x → LastOk K Z C ε P T s0 x := by
  have hΛ := last_Λ_pos K
  have hβ := last_β_pos K
  have hC := last_C₀_pos K
  have hB0 := last_B_pos K
  have hC1 : 0 < 2 * K.β * (2 * K.Λ + 3) := by positivity
  have hC2 : 0 < Real.exp K.B * K.B := by positivity
  refine ⟨2 * K.β * (2 * K.Λ + 3) + Real.exp K.B * K.B, by positivity, fun Z => ⟨lastFam K Z, fun ε hε => ?_⟩⟩
  set E : ℝ := ε / Real.exp K.B with hE
  have hE0 : 0 < E := by positivity
  have hE1 : Real.exp K.B * E = ε := by rw [hE]; field_simp
  have hE2 : E ≤ ε := div_le_self hε.le (Real.one_le_exp hB0.le)
  set δ : ℝ := min (ε / (1 + 2 * K.β)) (E / (8 * K.β * K.Λ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : (1 + 2 * K.β) * δ ≤ ε := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hδ2 : 2 * K.β * (K.Λ * δ) ≤ E / 4 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (ε / (1 + 2 * K.β)) (E / (8 * K.β * K.Λ)))
    rw [← hδ] at this
    linarith
  have hδ3 : δ ≤ ε := by nlinarith
  refine ⟨E / (8 * K.β * K.C₀), by positivity, eventually_atTop.1 ?_⟩
  have hε' : 2 * K.β * (K.C₀ * (E / (8 * K.β * K.C₀))) = E / 4 := by field_simp; norm_num
  filter_upwards [last_calLe K Z hδ0, last_small K (by positivity : 0 < E / 4), eventually_ge_atTop 9]
    with n h1 h2 hn P T s0 hB hN hF hcal hs0 x _ hc
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨-, -, hsT, -⟩ := last_isS0 hs0
  have h3 := h1 P T hB hcal
  -- the error of (c) and (d)
  have h4 : K.βn n * (K.Λ * δ + K.C₀ * (E / (8 * K.β * K.C₀)) + 2 * K.Λ / Real.log n ^ 2) +
      K.B ^ 2 * K.q n / n ≤ E := by
    have : K.βn n * (K.Λ * δ + K.C₀ * (E / (8 * K.β * K.C₀)) + 2 * K.Λ / Real.log n ^ 2) ≤
        2 * K.β * (K.Λ * δ + K.C₀ * (E / (8 * K.β * K.C₀)) + 2 * K.Λ / Real.log n ^ 2) :=
      mul_le_mul_of_nonneg_right (last_βn_le K hn) (by positivity)
    rw [mul_add, mul_add] at this
    linarith [h2.1, h2.2]
  have h5 : 0 ≤ K.B ^ 2 * K.q n / n := by positivity
  have hom : ∀ J, 0 ≤ ∑ y ∈ clsSet K Z P s0 J, om P s0 T y := fun J => sum_nonneg fun y _ => by
    unfold om; positivity
  refine ⟨fun y t ht => ?_, fun J i hi => ?_, fun J i hi => ?_, fun J t ht => ?_⟩
  · have hJ : Fin Z.M := ⟨0, Z.M_pos⟩
    obtain ⟨ht1, ht2⟩ := mem_Icc.1 ht
    linarith [lastA hn0 ht1 (h3 0 s0 x y hJ 0 hsT (Nat.zero_le _) t ht2)]
  · have := lastB hn hB hF hs0 hδ0.le (h3 1 s0 x x J i hsT (mem_Icc.1 hi).2 T le_rfl)
      (h3 2 s0 x x J i hsT (mem_Icc.1 hi).2 T le_rfl)
    refine le_trans (neg_le_neg ?_) this
    have : 0 ≤ Z.ν ^ (1 / 4 : ℝ) := Real.rpow_nonneg Z.ν_pos.le _
    refine add_le_add ?_ hδ1
    exact mul_le_mul_of_nonneg_right (by linarith) this
  · have := lastC hB hn hN hsT (h3 3 s0 x x J i hsT (mem_Icc.1 hi).2 T le_rfl)
    linarith
  · rcases le_total t s0 with hts | hts
    · have h6 := hc.f3 J t hts
      have h7 : 0 ≤ (2 * K.β * (2 * K.Λ + 3) + Real.exp K.B * K.B) * ∑ y ∈ clsSet K Z P s0 J, om P s0 T y :=
        mul_nonneg (by positivity) (hom J)
      have h8 : 0 ≤ ε * n := by positivity
      linarith
    · have h6 := lastD hB hn hN hc hts ht (h3 4 s0 x x J 0 hsT (Nat.zero_le _) t ht)
      have h7 : Real.exp K.B * (K.βn n * (K.Λ * δ + K.C₀ * (E / (8 * K.β * K.C₀)) + 2 * K.Λ / Real.log n ^ 2) +
          K.B ^ 2 * K.q n / n) * n ≤ ε * n := by
        rw [← hE1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le) hn'.le
      have h8 := mul_le_mul_of_nonneg_right (by linarith : Real.exp K.B * K.B ≤
        2 * K.β * (2 * K.Λ + 3) + Real.exp K.B * K.B) (hom J)
      linarith

end TriangleGame
