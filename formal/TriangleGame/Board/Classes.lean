module

public import TriangleGame.Board.ClassesKer

/-!
# Classes of vertices (Section 5 of `part2/finite.tex`)
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- Lemma 3 (`l:fk`), used for the kernels of a checkpoint. -/
theorem clsOk (K : Cst) (R : ℕ) (γ : ℝ) (hR : 0 < R) (hγ : 0 < γ) : ∃ M > 0, ∀ Z : Str, Z.R = R → Z.γ = γ →
    Z.M = M → ∀ (n : ℕ) (P : Course (Pr n)) (T : ℕ), Basic K P T → ∀ s ≤ T, ClsOk K Z P s (cls K Z P s) := by
  set N := ⌈K.T₁ * R⌉₊ with hN
  set L := ⌊K.C₀ / γ⌋₊ with hL
  obtain ⟨M, hM0, hM⟩ := fk_partition ((N + 1) * (N + 1) + (N + 1)) ((L + 1) ^ (N + 1)) hγ
  refine ⟨M, hM0, fun Z hZR hZγ hZM n P T h s hs => ?_⟩
  suffices hex : ∃ f, ClsOk K Z P s f by
    rw [cls, dite_eq_left hex]
    exact hex.choose_spec
  have hZN : Z.N K = N := by rw [Str.N, hZR]
  have hC := classes_C₀_pos K
  -- the start partition
  have hτ : ∀ x i, ⌊tau K Z.R P s x i / γ⌋₊ < L + 1 := fun x i =>
    Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right (classes_tau_le h hs x i) hγ.le))
  obtain ⟨g, hg1, hg2⟩ := hM n ((Fin (N + 1) × Fin (N + 1)) ⊕ Fin (N + 1)) (by simp)
    (Sum.elim (fun p x y => Dij K Z.R P s p.1 p.2 x y / K.C₀) fun i => Hi K Z.R P s i)
    (by
      rintro (p | i) x y
      · exact div_nonneg (classes_Dij_nonneg h hs _ _ x y) hC.le
      · exact classes_Hi_nonneg _ _ _ _ _ _ _)
    (by
      rintro (p | i) x y
      · exact (div_le_one hC).2 (classes_Dij_le h hs _ _ x y)
      · exact classes_Hi_le _ _ _ _ _ _ _)
    (Fin (N + 1) → Fin (L + 1)) (by simp) fun x i => ⟨⌊tau K Z.R P s x i / γ⌋₊, hτ x i⟩
  obtain rfl := hZM
  have hlt : ∀ i ∈ Icc 1 (Z.N K), i < N + 1 := fun i hi => by
    rw [hZN] at hi; exact Nat.lt_succ_of_le (mem_Icc.1 hi).2
  refine ⟨g, fun x x' hx i hi => ?_, fun i hi => ⟨?_, fun j hj => ?_⟩⟩
  · have h1 := congrArg Fin.val (congrFun (hg1 x x' hx) ⟨i, hlt i hi⟩)
    simp only at h1
    rw [hZγ, ← Int.natCast_floor_eq_floor (div_nonneg (classes_tau_nonneg K Z.R P s x i) hγ.le),
      ← Int.natCast_floor_eq_floor (div_nonneg (classes_tau_nonneg K Z.R P s x' i) hγ.le), h1]
  · rw [hZγ]
    exact hg2 (Sum.inr ⟨i, hlt i hi⟩)
  · rw [hZγ]
    exact hg2 (Sum.inl (⟨i, hlt i hi⟩, ⟨j, hlt j hj⟩))

/-! ### Averages and the total `ℓ¹` norm -/

section Avg

variable {n M : ℕ} (f : Fin n → Fin M)

theorem avgK_sub (W W' : Fin n → Fin n → ℝ) (x y : Fin n) :
    avgK f (fun x y => W x y - W' x y) x y = avgK f W x y - avgK f W' x y := by
  simp only [avgK, sum_sub_distrib, sub_div]

theorem avgK_sum {ι : Type*} (A : Finset ι) (W : ι → Fin n → Fin n → ℝ) (x y : Fin n) :
    avgK f (fun x y => ∑ a ∈ A, W a x y) x y = ∑ a ∈ A, avgK f (W a) x y := by
  simp only [avgK, ← sum_div]
  congr 1
  rw [sum_comm (s := A)]
  exact sum_congr rfl fun x' _ => sum_comm

theorem avgK_mul (c : ℝ) (W : Fin n → Fin n → ℝ) (x y : Fin n) :
    avgK f (fun x y => c * W x y) x y = c * avgK f W x y := by
  simp only [avgK, ← mul_sum, mul_div_assoc]

theorem avgK_abs_le (W : Fin n → Fin n → ℝ) (x y : Fin n) : |avgK f W x y| ≤ avgK f (fun x y => |W x y|) x y := by
  rw [avgK, avgK, abs_div, abs_of_nonneg (a := ((clsOf f x).card * (clsOf f y).card : ℝ)) (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)

/-- Averaging does not change the total sum. -/
theorem avgK_total (W : Fin n → Fin n → ℝ) : ∑ x, ∑ y, avgK f W x y = ∑ x, ∑ y, W x y := by
  have h1 := fkA_sum_mul (fun p : Fin n × Fin n => (f p.1, f p.2)) (fun p => W p.1 p.2) (fun _ => 1) fun _ _ _ => rfl
  simp only [mul_one, Fintype.sum_prod_type, fkA_eq_avgK] at h1
  exact h1

/-- Averaging does not increase the total `ℓ¹` norm. -/
theorem avgK_l1 (W : Fin n → Fin n → ℝ) : ∑ x, ∑ y, |avgK f W x y| ≤ ∑ x, ∑ y, |W x y| :=
  (sum_le_sum fun x _ => sum_le_sum fun y _ => avgK_abs_le f W x y).trans (avgK_total f _).le

/-- If the cut norm of `W₀ - (W₀)_𝒫` is small and `W` is close to `W₀` in the total `ℓ¹` norm, then the cut norm of
`W - W_𝒫` is small. -/
theorem cutLe_avgK_of_l1 {γ E : ℝ} {W W₀ : Fin n → Fin n → ℝ} (h : CutLe γ W₀ (avgK f W₀))
    (hE : ∑ x, ∑ y, |W x y - W₀ x y| ≤ E * n ^ 2) : CutLe (γ + 2 * E) W (avgK f W) := by
  intro X Y
  have hsub : ∀ U : Fin n → Fin n → ℝ, |∑ x ∈ X, ∑ y ∈ Y, U x y| ≤ ∑ x, ∑ y, |U x y| := fun U =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ Y) fun _ _ _ => abs_nonneg _)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _))
  have h1 := h X Y
  have h2 := (hsub fun x y => W x y - W₀ x y).trans hE
  have h3 := ((hsub (avgK f fun x y => W x y - W₀ x y)).trans (avgK_l1 f _)).trans hE
  have h4 : ∑ x ∈ X, ∑ y ∈ Y, (W x y - avgK f W x y) = ∑ x ∈ X, ∑ y ∈ Y, (W₀ x y - avgK f W₀ x y) +
      ∑ x ∈ X, ∑ y ∈ Y, (W x y - W₀ x y) - ∑ x ∈ X, ∑ y ∈ Y, avgK f (fun x y => W x y - W₀ x y) x y := by
    simp only [avgK_sub, sum_sub_distrib]
    ring
  rw [h4]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The cut norm of a sum of kernels. -/
theorem cutLe_avgK_sum {ι : Type*} (A : Finset ι) {γ : ℝ} {W : ι → Fin n → Fin n → ℝ}
    (h : ∀ a ∈ A, CutLe γ (W a) (avgK f (W a))) :
    CutLe (A.card * γ) (fun x y => ∑ a ∈ A, W a x y) (avgK f fun x y => ∑ a ∈ A, W a x y) := by
  intro X Y
  have h1 : ∑ x ∈ X, ∑ y ∈ Y, (∑ a ∈ A, W a x y - avgK f (fun x y => ∑ a ∈ A, W a x y) x y) =
      ∑ a ∈ A, ∑ x ∈ X, ∑ y ∈ Y, (W a x y - avgK f (W a) x y) := by
    rw [sum_comm (s := A)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm (s := A)]
    refine sum_congr rfl fun y _ => ?_
    rw [avgK_sum, sum_sub_distrib]
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a ha => h a ha X Y).trans (le_of_eq ?_))
  rw [sum_const, nsmul_eq_mul, mul_assoc]

theorem cutLe_avgK_mul {γ c : ℝ} (hc : 0 ≤ c) {W : Fin n → Fin n → ℝ} (h : CutLe γ W (avgK f W)) :
    CutLe (c * γ) (fun x y => c * W x y) (avgK f fun x y => c * W x y) := by
  intro X Y
  simp only [avgK_mul, ← mul_sub, ← mul_sum]
  rw [abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h X Y) hc

end Avg

/-- The length of the time from the checkpoint `s0` to `T`. -/
theorem classes_isS0 {K : Cst} {Z : Str} {n T s0 : ℕ} (h : IsS0 K Z n T s0) :
    s0 ≤ T ∧ ((T - s0 : ℕ) : ℝ) ≤ 2 * Z.ν * n * K.q n + 1 := by
  obtain ⟨w, h1, h2, rfl⟩ := h
  have hν := Z.ν_pos
  have hle : Z.ck K n (w - 1) ≤ T := by
    refine le_trans (Nat.ceil_le_ceil ?_) h1.le
    gcongr
    exact Nat.sub_le w 1
  refine ⟨hle, ?_⟩
  rw [Nat.cast_sub hle]
  have h3 : (T : ℝ) ≤ Z.ck K n (w + 1) := by exact_mod_cast h2
  have h4 : (Z.ck K n (w + 1) : ℝ) < (w + 1 : ℕ) * Z.ν * n * K.q n + 1 := Nat.ceil_lt_add_one (by positivity)
  have h5 : ((w - 1 : ℕ) : ℝ) * Z.ν * n * K.q n ≤ Z.ck K n (w - 1) := Nat.le_ceil _
  have h6 : (w : ℝ) - 1 ≤ (w - 1 : ℕ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show w ≤ w - 1 + 1 by omega)
  have h7 : 0 ≤ Z.ν * n * K.q n := by positivity
  have h8 := mul_le_mul_of_nonneg_right h6 h7
  push_cast at h4
  linarith

/-- The number of the pairs that are closed in the last two windows, counted twice. -/
theorem classes_last_closed {K : Cst} {Z : Str} {n T s0 : ℕ} (hn : 0 < n) {P : Course (Pr n)} (h : Basic K P T)
    (hs : IsS0 K Z n T s0) :
    2 * ((classes_win P s0 T).card : ℝ) ≤ (2 * K.β + 2) * (12 * Z.ν + 6 / n) * n ^ 2 := by
  have h1 := classes_win_card h s0
  have h2 := (classes_isS0 hs).2
  have h3 := classes_q_sq K hn
  have h4 : (1 : ℝ) ≤ K.q n := by exact_mod_cast classes_q_pos K hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hν := Z.ν_pos
  have h5 : ((T - s0 : ℕ) : ℝ) * (3 * K.q n) ≤ (2 * Z.ν * n * K.q n + 1) * (3 * K.q n) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h6 : Z.ν * n * (K.q n : ℝ) ^ 2 ≤ Z.ν * n * ((2 * K.β + 2) * n) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h7 : (K.q n : ℝ) ≤ (2 * K.β + 2) * n := le_trans (by nlinarith) h3
  have h8 : (2 * K.β + 2) * (12 * Z.ν + 6 / n) * n ^ 2 =
      12 * (Z.ν * n * ((2 * K.β + 2) * n)) + 6 * ((2 * K.β + 2) * n) := by field_simp
  rw [h8]
  nlinarith

/-- The change of `τ` between `s0` and `T`. -/
theorem classes_tau_change {K : Cst} {Z : Str} {n T s0 : ℕ} (hn : 0 < n) {P : Course (Pr n)}
    (hs : IsS0 K Z n T s0) (x : Fin n) (i : ℕ) :
    0 ≤ tau K Z.R P T x i - tau K Z.R P s0 x i ∧
      tau K Z.R P T x i - tau K Z.R P s0 x i ≤ 2 * Z.ν + 1 / n := by
  obtain ⟨hsT, hlen⟩ := classes_isS0 hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (1 : ℝ) ≤ K.q n := by exact_mod_cast classes_q_pos K hn
  have h1 := classes_tauN_min K Z.R P hsT x i
  have h2 := classes_tauN_le K Z.R P T x i
  have h3 : tauN K Z.R P s0 x i ≤ tauN K Z.R P T x i := by omega
  have h4 : tauN K Z.R P T x i ≤ tauN K Z.R P s0 x i + (T - s0) := by omega
  have h3' : (tauN K Z.R P s0 x i : ℝ) ≤ tauN K Z.R P T x i := by exact_mod_cast h3
  have h4' : (tauN K Z.R P T x i : ℝ) ≤ tauN K Z.R P s0 x i + (T - s0 : ℕ) := by exact_mod_cast h4
  have hnq : (0 : ℝ) < n * K.q n := by positivity
  rw [tau, tau, ← sub_div]
  refine ⟨div_nonneg (by linarith) hnq.le, (div_le_iff₀ hnq).2 ?_⟩
  have h5 : (2 * Z.ν + 1 / n) * (n * K.q n) = 2 * Z.ν * n * K.q n + K.q n := by field_simp
  rw [h5]
  linarith

/-- Lemma 4 (`l:avg`). The parts (a) and (b) of the lemma follow from the cut norms (see `ClassesUse.lean`). -/
theorem avgOk (K : Cst) (R : ℕ) : ∃ C > 0, ∀ Z : Str, Z.R = R → ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀,
    ∀ (P : Course (Pr n)) (T s0 : ℕ), Basic K P T → IsS0 K Z n T s0 → ClsOk K Z P s0 (cls K Z P s0) →
      AvgOk K Z (C * (Z.γ + Z.ν) + ε) P T s0 := by
  set N := ⌈K.T₁ * R⌉₊ with hN
  set c := 2 * K.β + 2 with hc
  set κ := ((N : ℝ) ^ 2 + 1) * (K.C₀ + 1) with hκ
  have hC := classes_C₀_pos K
  have hc0 : 0 < c := by rw [hc]; linarith [K.β_gt]
  have hκ1 : 1 ≤ κ := by rw [hκ]; nlinarith [sq_nonneg (N : ℝ)]
  have hκ2 : K.C₀ ≤ κ := by rw [hκ]; nlinarith [sq_nonneg (N : ℝ)]
  have hκ3 : (N : ℝ) ^ 2 * K.C₀ ≤ κ := by rw [hκ]; nlinarith [sq_nonneg (N : ℝ)]
  refine ⟨κ * (1 + 24 * c), by positivity, fun Z hZR ε hε => ⟨⌈12 * c * κ / ε⌉₊ + 1, fun n hn P T s0 h hs hcls => ?_⟩⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hZN : Z.N K = N := by rw [Str.N, hZR]
  have hγ := Z.γ_pos
  have hν := Z.ν_pos
  obtain ⟨hsT, hlen⟩ := classes_isS0 hs
  -- `b n²` bounds the number of the ordered pairs that are closed in between
  set b := c * (12 * Z.ν + 6 / n) with hb
  have hb0 : 0 ≤ b := by positivity
  have hbn : 2 * κ * b ≤ κ * (24 * c) * Z.ν + ε := by
    have h1 : 12 * c * κ / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
    have h2 : 12 * c * κ / n ≤ ε := by
      rw [div_le_iff₀ hn']
      rw [div_le_iff₀ hε] at h1
      linarith
    calc 2 * κ * b = κ * (24 * c) * Z.ν + 12 * c * κ / n := by rw [hb]; ring
      _ ≤ _ := by linarith
  have hfin : κ * (Z.γ + 2 * b) ≤ κ * (1 + 24 * c) * (Z.γ + Z.ν) + ε := by
    have h1 : 0 ≤ κ * (24 * c) * Z.γ := by positivity
    have h2 : 0 ≤ κ * Z.ν := by positivity
    nlinarith
  have hwin : ∑ x : Fin n, ∑ y : Fin n, (if s(x, y) ∈ classes_win P s0 T then (1 : ℝ) else 0) ≤ b * n ^ 2 :=
    (classes_sum_pairs _).trans (classes_last_closed hn0 h hs)
  -- the kernels `D^{ij}`
  have hD : ∀ i ∈ Icc 1 (Z.N K), ∀ j ∈ Icc 1 (Z.N K),
      CutLe (K.C₀ * (Z.γ + 2 * b)) (Dij K Z.R P T i j) (avgK (cls K Z P s0) (Dij K Z.R P T i j)) := by
    intro i hi j hj
    have h1 := cutLe_avgK_mul (cls K Z P s0) hC.le ((hcls.2 i hi).2 j hj)
    have h2 : (fun x y => K.C₀ * (Dij K Z.R P s0 i j x y / K.C₀)) = Dij K Z.R P s0 i j := by
      funext x y; field_simp
    rw [h2] at h1
    have h3 := cutLe_avgK_of_l1 (cls K Z P s0) (E := K.C₀ * b) (W := Dij K Z.R P T i j) h1 (by
      calc ∑ x, ∑ y, |Dij K Z.R P T i j x y - Dij K Z.R P s0 i j x y|
          ≤ ∑ x : Fin n, ∑ y : Fin n, K.C₀ * (if s(x, y) ∈ classes_win P s0 T then (1 : ℝ) else 0) :=
            sum_le_sum fun x _ => sum_le_sum fun y _ => (classes_Dij_change h hsT i j x y).trans (by simp)
        _ = K.C₀ * ∑ x : Fin n, ∑ y : Fin n, (if s(x, y) ∈ classes_win P s0 T then (1 : ℝ) else 0) := by
            simp only [← mul_sum]
        _ ≤ K.C₀ * (b * n ^ 2) := mul_le_mul_of_nonneg_left hwin hC.le
        _ = K.C₀ * b * n ^ 2 := by ring)
    exact cutLe_mono h3 (le_of_eq (by ring))
  have hgb : 0 ≤ Z.γ + 2 * b := by positivity
  refine ⟨fun i hi j hj => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · exact cutLe_mono (hD i hi j hj) ((mul_le_mul_of_nonneg_right hκ2 hgb).trans hfin)
  · have hi' := mem_Icc.1 hi
    have h1 : Dle K Z.R P T i = fun x y => ∑ p ∈ Icc 1 i ×ˢ Icc 1 (Z.N K), Dij K Z.R P T p.1 p.2 x y := by
      funext x y
      rw [hZN, hN, ← hZR]
      exact classes_Dle_eq h Z.R_pos i x y
    rw [h1]
    refine cutLe_mono (cutLe_avgK_sum (cls K Z P s0) (Icc 1 i ×ˢ Icc 1 (Z.N K))
      (γ := K.C₀ * (Z.γ + 2 * b)) (W := fun p => Dij K Z.R P T p.1 p.2) fun p hp => ?_) ?_
    · have h2 := mem_product.1 hp
      exact hD p.1 (mem_Icc.2 ⟨(mem_Icc.1 h2.1).1, (mem_Icc.1 h2.1).2.trans hi'.2⟩) p.2 h2.2
    · refine le_trans ?_ hfin
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hκ3) hgb
      refine mul_le_mul_of_nonneg_right ?_ hC.le
      rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel, hZN, sq]
      rw [hZN] at hi'
      exact_mod_cast Nat.mul_le_mul_right N hi'.2
  · refine cutLe_mono (cutLe_avgK_of_l1 (cls K Z P s0) (E := b) (hcls.2 i hi).1
      ((sum_le_sum fun x _ => sum_le_sum fun y _ => classes_Hi_change K Z.R P hsT i x y).trans hwin)) ?_
    exact (le_mul_of_one_le_left hgb hκ1).trans hfin
  · intro x x' hx i hi
    obtain rfl | hi0 := Nat.eq_zero_or_pos i
    · have h1 : ∀ z, tau K Z.R P T z 0 = 0 := by
        intro z
        have h2 : tauN K Z.R P T z 0 = 0 := by
          by_contra h3
          exact absurd (classes_cl_tauN h3) (Nat.not_le.2 (le_max_left 1 _))
        rw [tau, h2, Nat.cast_zero, zero_div]
      rw [h1, h1, sub_zero, abs_zero]
      positivity
    · have hq : (1 : ℝ) ≤ K.q n := by exact_mod_cast classes_q_pos K hn0
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (hcls.1 x x' hx i (mem_Icc.2 ⟨hi0, hi⟩))
      rw [← sub_div, abs_div, abs_of_pos hγ, div_lt_one hγ, abs_lt] at h1
      have h2 := classes_tau_change (K := K) (P := P) hn0 hs x i
      have h3 := classes_tau_change (K := K) (P := P) hn0 hs x' i
      have h4 : (0 : ℝ) < 1 / n := by positivity
      have h5 : (3 : ℝ) / n = 3 * (1 / n) := by ring
      rw [h5, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · have h1 : ∑ y, om P s0 T y ≤ b * n := by
      have h2 : ∑ y, om P s0 T y ≤ (∑ y : Fin n, ∑ z : Fin n,
          (if s(y, z) ∈ classes_win P s0 T then (1 : ℝ) else 0)) / n := by
        rw [sum_div]
        exact sum_le_sum fun y _ => div_le_div_of_nonneg_right (classes_om_le P s0 T y) hn'.le
      refine h2.trans ((div_le_iff₀ hn').2 (hwin.trans (le_of_eq (by ring))))
    refine h1.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hfin) hn'.le)
    nlinarith

end TriangleGame
