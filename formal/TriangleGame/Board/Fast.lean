module

public import TriangleGame.Board.FastFull
public import TriangleGame.Board.FastFlag

/-!
# Fast partners, and flagged vertices are killed
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- Lemma 12 (`B:fast`) of the text with constants. -/
theorem fastOk (K : Cst) : ∃ ν₀ > 0, ∀ Z : Str, Z.ν ≤ ν₀ → ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ),
    Basic K P T → (∀ t < T, StrTurn K Z P t) → FastOk K Z P T := by
  have hρ := K.ρ_pos
  refine ⟨(K.ρ / 80) ^ 3, by positivity, fun Z hZ => ?_⟩
  have hν := Z.ν_pos
  have hσ : 0 < Z.σ := Real.rpow_pos_of_pos hν _
  have hσθ : Z.σ ≤ Z.θ := Real.rpow_le_rpow_of_exponent_ge hν Z.ν_le (by norm_num)
  have hσ3 : Z.σ ^ 3 = Z.ν := by
    unfold Str.σ
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
  have hσρ : 80 * Z.σ ≤ K.ρ := by
    have : Z.σ ≤ K.ρ / 80 := le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (hσ3 ▸ hZ)
    linarith
  obtain ⟨N₀, hN⟩ := fast_q_large K (1 / Z.σ)
  refine ⟨N₀, fun n hn P T hB hS w x => ?_⟩
  have hq1 : 1 ≤ Z.σ * K.q n := by
    have := hN n hn
    rwa [div_le_iff₀' hσ] at this
  have hq : (0 : ℝ) < K.q n := by
    by_contra h
    nlinarith [not_lt.1 h]
  have hq2 := fast_q_sq K n
  set b := min (Z.ck K n (w + 2)) T with hb
  -- the number of full plays
  have hE : ∀ v, ((fastFull K Z P w b v).card : ℝ) ≤ Z.σ * K.q n := by
    intro v
    have h1 := fast_fullPlays_card K Z P T w b (min_le_right _ _) (min_le_left _ _) hB.turn hS v
    have h2 : ((b - Z.ck K n w : ℕ) : ℝ) ≤ 2 * Z.ν * n * K.q n + 1 := by
      have h3 : b - Z.ck K n w ≤ Z.ck K n (w + 2) - Z.ck K n w := Nat.sub_le_sub_right (min_le_left _ _) _
      have h4 := fast_ck_two Z K n w
      have h5 : ((Z.ck K n (w + 2) - Z.ck K n w : ℕ) : ℝ) = Z.ck K n (w + 2) - Z.ck K n w :=
        Nat.cast_sub (fast_ck_mono Z K n (by omega))
      have h6 : ((b - Z.ck K n w : ℕ) : ℝ) ≤ (Z.ck K n (w + 2) - Z.ck K n w : ℕ) := by exact_mod_cast h3
      linarith
    have h3 : 1 ≤ Z.ν * (K.q n : ℝ) ^ 3 := by
      rw [← hσ3, ← mul_pow]; exact one_le_pow₀ hq1
    have h4 : 2 * Z.ν * n * K.q n ≤ Z.ν * (K.q n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hq2 (mul_pos hν hq).le
      linarith
    have h5 : ((fastFull K Z P w b v).card : ℝ) * (K.ρ * K.q n / 20) * (Z.σ * K.q n) ≤
        (Z.σ * K.q n) * (K.ρ * K.q n / 20) * (Z.σ * K.q n) := by
      refine h1.trans ?_
      have h6 : (Z.σ ^ 2 * (K.q n : ℝ) ^ 3) * (80 * Z.σ) ≤ (Z.σ ^ 2 * (K.q n : ℝ) ^ 3) * K.ρ :=
        mul_le_mul_of_nonneg_left hσρ (by positivity)
      rw [← hσ3] at h3 h4 h2
      linarith
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h5 (by linarith)) (by positivity)
  have h1 := fast_count K Z P T w b (min_le_right _ _) hB.turn (by linarith)
    (mul_le_mul_of_nonneg_right hσθ hq.le)
    (fun v => (hE v).trans (mul_le_mul_of_nonneg_right hσθ hq.le)) x
  have h2 := hE x
  refine le_trans (le_of_eq ?_) (h1.trans (by linarith : _ ≤ 3 * Z.σ * K.q n))
  congr!

/-- Lemma 5 (`l:flag`) of `part2/finite.tex`. -/
theorem flagOk (K : Cst) (Z : Str) : ∃ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ), Basic K P T →
    NbhOk K ε P T → BulkOk K Z.R ε P T → PairOk K ε P T → (∀ t < T, StrTurn K Z P t) → FlagOk K Z P T := by
  have hρ := K.ρ_pos
  have hν := Z.ν_pos
  have hξ := Z.ξ_pos
  set A : ℝ := 1 + (Z.M * (Z.N K * Z.N K) : ℕ) + (Z.M * Z.N K : ℕ) + Z.M with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨N₀, hN⟩ := fast_q_large K (2 / Z.ν)
  refine ⟨Z.ξ * Z.ν * K.ρ / (16 * A), by positivity, max N₀ 1, fun n hn P T hB h1 h2 h3 hS w hw => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine (fast_flag_kill hw hB.turn hS).resolve_right fun h4 => ?_
  have hs : Z.ck K n w ≤ T := (fast_ck_mono Z K n (Nat.le_succ w)).trans hw
  have h5 := fast_flagged_card hn1 hs h1 h2 h3
  have h6 : A * (Z.ξ * Z.ν * K.ρ / (16 * A) / Z.ξ * n) = Z.ν * K.ρ * n / 16 := by
    field_simp
  rw [← hA, h6] at h5
  have hq1 : 2 ≤ Z.ν * K.q n := by
    have := hN n ((le_max_left _ _).trans hn)
    rwa [div_le_iff₀' hν] at this
  have hq0 : (0 : ℝ) ≤ K.q n := Nat.cast_nonneg _
  have h7 : 2 ≤ Z.ν * n * K.q n := by nlinarith
  have h8 := fast_ck_one Z K n w
  have h9 : Z.ν * n * K.q n / 2 * (K.ρ * K.q n / 8) ≤ Z.ν * K.ρ * n / 16 * n :=
    calc _ ≤ ((Z.ck K n (w + 1) : ℝ) - Z.ck K n w) * (K.ρ * K.q n / 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := h4
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by linarith)
  have h10 := mul_le_mul_of_nonneg_left (fast_q_sq K n) (by positivity : 0 ≤ Z.ν * K.ρ * n / 16)
  have h11 : 0 < Z.ν * K.ρ * n / 16 * n := by positivity
  linarith

/-- Nothing is flagged at time `0`, because nothing is closed. -/
theorem fast_clean_zero (K : Cst) (Z : Str) {n : ℕ} (P : Course (Pr n)) (x : Fin n) : Clean K Z P 0 x := by
  have hξ := Z.ξ_pos
  have hξn : 0 ≤ Z.ξ * n := by positivity
  refine ⟨fun t ht => ?_, fun J i _ j _ => ?_, fun J t ht => ?_⟩
  · have h0 : ∀ y, t y = 0 := fun y => Nat.le_zero.1 (ht y)
    simpa [h0, Nt, Nb, redAt, Dt] using hξn
  · simp [DelF, DelA, hξ.le]
  · obtain rfl := Nat.le_zero.1 ht
    simp only [Wt, Qt, Dt, range_zero, sum_empty, mul_zero, sum_const_zero, zero_div, Real.exp_zero, sum_const,
      nsmul_eq_mul, mul_one]
    have : ((clsSet K Z P 0 J ∩ Ot P 0 x).card : ℝ) ≤ (clsSet K Z P 0 J).card := by
      exact_mod_cast card_le_card inter_subset_left
    linarith

/-- A vertex with an open pair at time `T` is not flagged at `s0`. -/
theorem clean_of_isS0 (K : Cst) (Z : Str) : ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T s0 : ℕ), Basic K P T →
    FlagOk K Z P T → IsS0 K Z n T s0 → ∀ x, (Ot P T x).Nonempty → Clean K Z P s0 x := by
  refine ⟨0, fun n _ P T s0 _ hF ⟨w, h1, _, h3⟩ x hx => ?_⟩
  subst h3
  rcases w with _ | w
  · simpa [fast_ck_zero] using fast_clean_zero K Z P x
  · by_contra hc
    have h4 := hF w h1.le x hc
    obtain ⟨y, hy⟩ := hx
    have h5 := fast_Ot_anti P h1.le x hy
    rw [h4] at h5
    exact notMem_empty _ h5

end TriangleGame
