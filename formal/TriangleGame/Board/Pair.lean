module

public import TriangleGame.Board.Err
public import TriangleGame.Board.PairRep
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 2 of `part2/finite.tex`: a pair is closed by its common neighbours
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T : ℕ} {X Y : Finset (Fin n)} {tx : Fin n → ℕ}

/-- The sum of the proposition, written with the changes in the single turns. -/
theorem pair_telescope (htx : ∀ x, tx x ≤ T) :
    ∑ x ∈ X, ∑ y ∈ Y ∩ Ot P (tx x) x, Wt K P (tx x) x y ≤ X.card * Y.card +
      ∑ t ∈ range T, ∑ x, ∑ y, pairM X Y tx t x y * (pairH K P (t + 1) x y - pairH K P t x y) := by
  have h0 : ∀ x y, pairH K P 0 x y ≤ 1 := by
    intro x y
    unfold pairH
    rw [pair_Wt_zero]
    split_ifs <;> norm_num
  have h1 : ∀ x ∈ X, ∀ y ∈ Y, pairH K P (tx x) x y ≤
      1 + ∑ t ∈ range T, pairM X Y tx t x y * (pairH K P (t + 1) x y - pairH K P t x y) := by
    intro x hx y hy
    have e : ∑ t ∈ range T, pairM X Y tx t x y * (pairH K P (t + 1) x y - pairH K P t x y) =
        ∑ t ∈ range (tx x), (pairH K P (t + 1) x y - pairH K P t x y) := by
      have : range (tx x) = (range T).filter (fun t => t < tx x) := by
        ext t
        have := htx x
        simp only [mem_filter, mem_range]
        omega
      rw [this, sum_filter]
      refine sum_congr rfl fun t _ => ?_
      unfold pairM
      simp [hx, hy]
    rw [e, sum_range_sub (fun t => pairH K P t x y)]
    linarith [h0 x y]
  have h2 : ∑ x ∈ X, ∑ y ∈ Y ∩ Ot P (tx x) x, Wt K P (tx x) x y = ∑ x ∈ X, ∑ y ∈ Y, pairH K P (tx x) x y := by
    refine sum_congr rfl fun x _ => ?_
    rw [← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    simp only [pair_mem_Ot, pairH]
  have h3 : ∑ t ∈ range T, ∑ x, ∑ y, pairM X Y tx t x y * (pairH K P (t + 1) x y - pairH K P t x y) =
      ∑ x ∈ X, ∑ y ∈ Y, ∑ t ∈ range T, pairM X Y tx t x y * (pairH K P (t + 1) x y - pairH K P t x y) := by
    rw [sum_comm, ← sum_subset (subset_univ X)]
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_comm, ← sum_subset (subset_univ Y)]
      intro y _ hy
      exact sum_eq_zero fun t _ => by simp [pairM, hy]
    · intro x _ hx
      exact sum_eq_zero fun t _ => sum_eq_zero fun y _ => by simp [pairM, hx]
  rw [h2, h3]
  refine (sum_le_sum fun x hx => sum_le_sum fun y hy => h1 x hx y hy).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]

/-- The inequality of the proposition with explicit errors. -/
theorem pair_explicit (hB : Basic K P T) (hn : 0 < n) (hβ : K.βn n ≤ 2 * K.β) (hq0 : 0 < K.q n)
    (hq : K.βn n * (K.C₀ ^ 2 * (2 * K.q n) / n) ≤ 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hN : NbhOk K ε₂ P T) (hc : CalLe K P (pairF K X Y tx) T (ε₁ * n ^ 2)) (htx : ∀ x, tx x ≤ T) :
    ∑ x ∈ X, ∑ y ∈ Y ∩ Ot P (tx x) x, Wt K P (tx x) x y ≤ X.card * Y.card +
      (8 * K.Λ * Real.exp K.B * K.β * ε₁ + 4 * K.β * K.C₀ * Real.exp K.B * ε₂ +
        pairC₁ K * K.C₀ * (K.q n / n)) * n ^ 2 := by
  have hB0 := hB.toBasic0
  have h0 := pair_Λ_pos K
  have hC := pair_C₀_pos K
  have hβ0 := K.β_gt
  have hE := Real.exp_pos K.B
  have hq' : (0 : ℝ) < K.q n := by exact_mod_cast hq0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : 0 < pairN K n := by unfold pairN; positivity
  have hC₁ : 0 ≤ pairC₁ K := by unfold pairC₁; positivity
  -- the sums over all turns: threats, and the two sums over the free claims
  set A := ∑ s ∈ range T, pairG K X Y tx P s (P s).m with hA
  set Bf := ∑ s ∈ range T, ∑ x, ∑ k, pairD K P s x k * pairA K X Y tx P s x k with hBf
  set Bb := ∑ s ∈ range T, ∑ x, ∑ k, pairD K P s x k * pairB K X Y tx P s x k with hBb
  have h1 : ∑ t ∈ range T, ∑ x, ∑ y, pairM X Y tx t x y * (pairH K P (t + 1) x y - pairH K P t x y) ≤
      -A + K.βn n / n * Bb + pairC₁ K * T := by
    have : ∀ t ∈ range T, ∑ x, ∑ y, pairM X Y tx t x y * (pairH K P (t + 1) x y - pairH K P t x y) ≤
        -pairG K X Y tx P t (P t).m + K.βn n / n * (∑ x, ∑ z, pairD K P t x z * pairB K X Y tx P t x z) + pairC₁ K := by
      intro t ht
      have ht := mem_range.1 ht
      have ho : (P t).m ∈ op P t := hB0.legal.maker_mem t ht
      obtain ⟨a, b, hm⟩ : ∃ a b, (P t).m = s(a, b) := by
        induction (P t).m using Sym2.ind with
        | _ a b => exact ⟨a, b, rfl⟩
      have := pair_turn (X := X) (Y := Y) (tx := tx) hB0 hn hβ hq ht hm
      rw [hm] at ho ⊢
      rwa [pairG_eq K P t (pair_ne_of_op ho)]
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    ring
  -- calibration
  have h2 : K.q n / n * Bf - K.q n / n * pairN K n * (ε₁ * n ^ 2) ≤ A := by
    have h3 := (abs_le.1 hc.2).2
    have e : ∑ s ∈ range T, (gs K P s * ∑ e ∈ (P s).free, pairF K X Y tx P s e -
        (n : ℝ) / K.q n * pairF K X Y tx P s (P s).m) = (Bf - n / K.q n * A) / pairN K n := by
      rw [hBf, hA, mul_sum, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun s hs => ?_
      have hs := mem_range.1 hs
      rw [pairF_eq hB0 hβ hq0 hs.le (hB0.legal.maker_mem s hs)]
      have e1 : ∑ e ∈ (P s).free, pairF K X Y tx P s e = (∑ e ∈ (P s).free, pairG K X Y tx P s e) / pairN K n := by
        rw [sum_div]
        exact sum_congr rfl fun e he => pairF_eq hB0 hβ hq0 hs.le (pair_free_op hB0 hs he)
      have e2 : ∑ x, ∑ k, pairD K P s x k * pairA K X Y tx P s x k =
          gs K P s * ∑ e ∈ (P s).free, pairG K X Y tx P s e := by
        rw [pairG_sum, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        unfold pairD
        split_ifs <;> simp
      rw [e1, e2]; ring
    rw [e, div_le_iff₀ hN'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (div_pos hq' hn').le
    have e5 : (K.q n : ℝ) / n * (Bf - n / K.q n * A) = K.q n / n * Bf - A := by field_simp
    rw [e5] at h4
    linarith
  -- Lemma 1
  have h3 : K.βn n / n * Bb ≤ K.q n / n * Bf + K.βn n * (2 * K.C₀ * Real.exp K.B * ε₂ * n ^ 2) := by
    have h4 := pair_balance (X := X) (Y := Y) (tx := tx) hB0 hβ hN
    have e : ∑ s ∈ range T, ∑ x, ∑ k, pairD K P s x k *
        (pairB K X Y tx P s x k / n - pairA K X Y tx P s x k / K.q n) = Bb / n - Bf / K.q n := by
      rw [hBf, hBb]
      simp only [sum_div, mul_sub, sum_sub_distrib, ← mul_div_assoc]
    rw [e] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (pair_βn_nonneg K n)
    have e6 : K.βn n * (Bb / n - Bf / K.q n) = K.βn n / n * Bb - K.q n / n * Bf := by
      unfold Cst.βn; field_simp
    rw [e6] at h5
    linarith
  have h6 := pair_telescope (K := K) (P := P) (X := X) (Y := Y) htx
  have h7 : pairC₁ K * T ≤ pairC₁ K * K.C₀ * (K.q n / n) * n ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hB.turns hC₁).trans (le_of_eq ?_)
    field_simp
  have h8 : K.q n / n * pairN K n * (ε₁ * n ^ 2) ≤ 8 * K.Λ * Real.exp K.B * K.β * ε₁ * n ^ 2 := by
    have e : K.q n / n * pairN K n * (ε₁ * n ^ 2) = 4 * K.Λ * Real.exp K.B * ε₁ * n ^ 2 * K.βn n := by
      unfold pairN Cst.βn; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left hβ (by positivity)).trans (le_of_eq (by ring))
  have h9 : K.βn n * (2 * K.C₀ * Real.exp K.B * ε₂ * n ^ 2) ≤ 4 * K.β * K.C₀ * Real.exp K.B * ε₂ * n ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hβ (by positivity)).trans (le_of_eq (by ring))
  linarith

/-! ### Large `n` -/

theorem pair_q_ge (K : Cst) (n : ℕ) : √(K.β * n) ≤ K.q n := Nat.le_ceil _

theorem pair_q_pos (K : Cst) {n : ℕ} (hn : 0 < n) : 0 < K.q n := by
  have := K.β_gt
  exact Nat.ceil_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem pair_βn_le (K : Cst) {n : ℕ} (hn : 3 ≤ n) : K.βn n ≤ 2 * K.β := by
  have h0 := K.β_gt
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (K.q n : ℝ) ≤ √(K.β * n) + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have h2 : 6 ≤ K.β * n := by nlinarith
  have h3 := Real.sq_sqrt (by linarith : 0 ≤ K.β * n)
  have h4 : (5 : ℝ) / 2 - 1 / 10 ≤ √(K.β * n) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  unfold Cst.βn
  rw [div_le_iff₀ (by linarith)]
  have h5 : (K.q n : ℝ) ^ 2 ≤ (√(K.β * n) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  nlinarith [Real.sqrt_nonneg (K.β * n)]

/-- `q ≤ c n` for large `n`. -/
theorem pair_q_small (K : Cst) {c : ℝ} (hc : 0 < c) : ∃ N₀ : ℕ, ∀ n ≥ N₀, (K.q n : ℝ) / n ≤ c := by
  have h0 := K.β_gt
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * K.β / c ^ 2)
  refine ⟨max N 3, fun n hn => ?_⟩
  have h3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : 2 * K.β / c ^ 2 ≤ n := hN.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 := pair_βn_le K h3
  unfold Cst.βn at h2
  refine le_of_sq_le_sq ?_ hc.le
  rw [div_pow]
  have e : (K.q n : ℝ) ^ 2 / n ^ 2 = (K.q n : ℝ) ^ 2 / n / n := by field_simp
  rw [e, div_le_iff₀ hn']
  linarith

theorem pair_log_sq (K : Cst) : ∃ N₀ : ℕ, ∀ n ≥ N₀, Real.log n ^ 2 ≤ K.q n := by
  have h0 := K.β_gt
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n ((le_max_left _ _).trans hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.rpow_two,
    ← Real.sqrt_eq_rpow] at h1
  exact h1.trans ((Real.sqrt_le_sqrt (by nlinarith)).trans (pair_q_ge K n))

/-! ### The proposition -/

/-- The parameters `X`, `Y`, `(t_x)` of the tests. -/
abbrev PairIdx (n : ℕ) : Type := Finset (Fin n) × Finset (Fin n) × (Fin n → Fin (n ^ 2 + 1))

theorem pair_card (n : ℕ) : Fintype.card (PairIdx n) = 2 ^ n * (2 ^ n * (n ^ 2 + 1) ^ n) := by
  simp [PairIdx]

theorem pair_card_pos (n : ℕ) : (0 : ℝ) < Fintype.card (PairIdx n) := by
  rw [pair_card]
  positivity

/-- The logarithm of the number of tests is of the order `n ln n`. -/
theorem pair_log_card {n : ℕ} (hn : 3 ≤ n) : Real.log (Fintype.card (PairIdx n)) ≤ 5 * n * Real.log n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.log ((n : ℝ) ^ 2 + 1) ≤ 3 * Real.log n := by
    have : 3 * Real.log n = Real.log ((n : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])
  rw [pair_card]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow]
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ n)
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ n)
  linarith

/-- The tests of the proof of `p:pair`, with equal weights. -/
noncomputable def pairFam (K : Cst) (n : ℕ) : TestFam n where
  ι := PairIdx n
  F i := pairF K i.1 i.2.1 fun x => i.2.2 x
  w _ := 1 / Fintype.card (PairIdx n)
  w_pos _ := div_pos one_pos (pair_card_pos n)
  w_sum := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self (pair_card_pos n).ne']
  bdd i P t e := pairF_abs K P t e
  adapted i := pairF_adapted K _ _ _

/-- Proposition 2 (`p:pair`): if the free claims are calibrated for the tests `pairFam`, the weights `W_t(x,y)` of the
open pairs between `X` and `Y`, each `x` stopped at its own time, have a sum of at most `|X||Y| + ε n²`. -/
theorem pairOk (K : Cst) : ∃ fam : ∀ n, TestFam n, ∀ ε > 0, ∃ ε' > 0, ∃ N₀, ∀ n ≥ N₀,
    ∀ (P : Course (Pr n)) (T : ℕ), Basic K P T → NbhOk K ε' P T → (fam n).Cal K P T → PairOk K ε P T := by
  refine ⟨pairFam K, fun ε hε => ?_⟩
  have h0 := pair_Λ_pos K
  have hC := pair_C₀_pos K
  have hβ0 := K.β_gt
  have hE := Real.exp_pos K.B
  have hC₁ : 0 < pairC₁ K := by unfold pairC₁; positivity
  set c₁ := 8 * K.Λ * Real.exp K.B * K.β
  set c₂ := 4 * K.β * K.C₀ * Real.exp K.B
  set c₃ := pairC₁ K * K.C₀
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hc₃ : 0 < c₃ := by positivity
  have hε₁ : 0 < ε / (3 * c₁) := by positivity
  obtain ⟨N₁, hN₁⟩ := cal_bulk K (5 + 16 * K.β ^ 2 * K.C₀ ^ 3) hε₁
  obtain ⟨N₂, hN₂⟩ := pair_log_sq K
  obtain ⟨N₃, hN₃⟩ := pair_q_small K (by positivity : 0 < ε / (3 * c₃))
  obtain ⟨N₄, hN₄⟩ := pair_q_small K (by positivity : 0 < 1 / (4 * K.β * K.C₀ ^ 2))
  refine ⟨ε / (3 * c₂), by positivity, N₁ + N₂ + N₃ + N₄ + 3, fun n hn P T hB hN hcal X Y tx htx => ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hβ := pair_βn_le K hn3
  have hq0 := pair_q_pos K hn0
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hq : K.βn n * (K.C₀ ^ 2 * (2 * K.q n) / n) ≤ 1 := by
    have h1 := hN₄ n (by omega)
    have e : K.C₀ ^ 2 * (2 * K.q n) / n = 2 * K.C₀ ^ 2 * (K.q n / n) := by ring
    rw [e]
    refine (mul_le_mul hβ (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) (by positivity)).trans
      (le_of_eq ?_)
    field_simp
    norm_num
  have hT : ∀ x, tx x < n ^ 2 + 1 := fun x => Nat.lt_succ_of_le ((htx x).trans hB.turns')
  have hc : CalLe K P (pairF K X Y tx) T (ε / (3 * c₁) * n ^ 2) := by
    refine hN₁ n (by omega) P T hB.toBasic0 (pairF K X Y tx) (1 / Fintype.card (PairIdx n))
      (div_pos one_pos (pair_card_pos n)) (fun s e => pairF_abs K P s e) ?_ T le_rfl ?_
      (hcal (X, Y, fun x => ⟨tx x, hT x⟩) T le_rfl)
    · rw [one_div_one_div]
      refine (pair_log_card hn3).trans ?_
      gcongr
      linarith [(by positivity : 0 ≤ 16 * K.β ^ 2 * K.C₀ ^ 3)]
    · refine (pairF_Vsum hB hn0 hβ hq0 hq hL (hN₂ n (by omega)) le_rfl).trans ?_
      gcongr
      norm_num
  refine (pair_explicit hB hn0 hβ hq0 hq hε₁.le (by positivity) hN hc htx).trans ?_
  have h3 := mul_le_mul_of_nonneg_left (hN₃ n (by omega)) hc₃.le
  have e1 : c₁ * (ε / (3 * c₁)) = ε / 3 := by field_simp
  have e2 : c₂ * (ε / (3 * c₂)) = ε / 3 := by field_simp
  have e3 : c₃ * (ε / (3 * c₃)) = ε / 3 := by field_simp
  rw [e3] at h3
  rw [e1, e2]
  gcongr
  linarith

end TriangleGame
