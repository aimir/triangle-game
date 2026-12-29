module

public import TriangleGame.Board.LastRep

/-!
# Lemma 6(d) (`l:last`): the weights `W^{fr}` and their movement
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T t s0 : ℕ} {x : Fin n}

/-- `Q^{fr}_t(x,y)`: the data of the partner `y` are frozen at `s0`. -/
noncomputable def lastQ (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x y : Fin n) : ℝ :=
  (∑ z, Dt K P t x z * Dt K P s0 y z) / n

/-- `e^{-B} W^{fr}_t(x,y)`. -/
noncomputable def lastE (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x y : Fin n) : ℝ :=
  Real.exp (K.βn n * lastQ K P s0 t x y - K.B)

theorem lastQ_mono (K : Cst) (P : Course (Pr n)) (s0 : ℕ) {s t : ℕ} (h : s ≤ t) (x y : Fin n) :
    lastQ K P s0 s x y ≤ lastQ K P s0 t x y := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (Nat.cast_nonneg n)
  exact mul_le_mul_of_nonneg_right (last_Dt_mono K P h x z) (last_Dt_nonneg K P s0 y z)

theorem lastE_mono (K : Cst) (P : Course (Pr n)) (s0 : ℕ) {s t : ℕ} (h : s ≤ t) (x y : Fin n) :
    lastE K P s0 s x y ≤ lastE K P s0 t x y :=
  Real.exp_le_exp.2 (sub_le_sub_right (mul_le_mul_of_nonneg_left (lastQ_mono K P s0 h x y) (last_βn_nonneg K n)) _)

theorem last_βC (K : Cst) (hn : 9 ≤ n) : K.βn n * K.C₀ ^ 2 ≤ K.B :=
  mul_le_mul_of_nonneg_right (last_βn_le K hn) (sq_nonneg _)

theorem last_Q_le (hB : Basic K P T) (hn : 0 < n) {s u : ℕ} (hs : s ≤ T) (hu : u ≤ T) (x y : Fin n) :
    (∑ z, Dt K P s x z * Dt K P u y z) / n ≤ K.C₀ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  calc _ ≤ ∑ _z : Fin n, K.C₀ * K.C₀ := sum_le_sum fun z _ => mul_le_mul (last_Dt_le hB hs x z)
        (last_Dt_le hB hu y z) (last_Dt_nonneg K P u y z) (last_C₀_pos K).le
    _ = _ := by simp; ring

theorem lastE_le (hB : Basic K P T) (hn : 9 ≤ n) (hs0 : s0 ≤ T) (ht : t ≤ T) (x y : Fin n) :
    lastE K P s0 t x y ≤ 1 := by
  refine Real.exp_le_one_iff.2 (sub_nonpos.2 (le_trans ?_ (last_βC K hn)))
  exact mul_le_mul_of_nonneg_left (last_Q_le hB (by omega) ht hs0 x y) (last_βn_nonneg K n)

/-- The growth of the exponent in turn `t`. -/
noncomputable def lastInc (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x y : Fin n) : ℝ :=
  K.βn n / n * (gs K P t * ∑ k, if s(x, k) ∈ (P t).free then Dt K P s0 k y else 0)

/-- The number of the free claims at `x` in turn `t`. -/
noncomputable def lastU (P : Course (Pr n)) (t : ℕ) (x : Fin n) : ℝ :=
  ∑ k, if s(x, k) ∈ (P t).free then (1 : ℝ) else 0

theorem lastU_nonneg (P : Course (Pr n)) (t : ℕ) (x : Fin n) : 0 ≤ lastU P t x :=
  sum_nonneg fun k _ => by split_ifs <;> norm_num

theorem lastQ_step (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x y : Fin n) :
    K.βn n * lastQ K P s0 (t + 1) x y - K.βn n * lastQ K P s0 t x y = lastInc K P s0 t x y := by
  have h : ∀ z, Dt K P (t + 1) x z = Dt K P t x z + if s(x, z) ∈ (P t).free then gs K P t else 0 := fun z => by
    rw [Dt, sum_range_succ]; rfl
  rw [← mul_sub, lastQ, lastQ, ← sub_div, ← sum_sub_distrib, lastInc, mul_sum, mul_div_assoc', div_mul_eq_mul_div]
  congr 2
  refine sum_congr rfl fun z _ => ?_
  rw [h, last_Dt_comm K P s0 z y]
  split_ifs <;> ring

theorem lastInc_nonneg (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x y : Fin n) : 0 ≤ lastInc K P s0 t x y := by
  refine mul_nonneg (div_nonneg (last_βn_nonneg K n) (Nat.cast_nonneg n)) (mul_nonneg (last_gs_nonneg K P t)
    (sum_nonneg fun k _ => ?_))
  split_ifs
  exacts [last_Dt_nonneg K P s0 k y, le_rfl]

theorem lastInc_le (hB : Basic K P T) (hn : 9 ≤ n) (hs0 : s0 ≤ T) (ht : t < T) (x y : Fin n) :
    lastInc K P s0 t x y ≤ K.B / n * lastU P t x := by
  have hC := (last_C₀_pos K).le
  have h1 : ∑ k, (if s(x, k) ∈ (P t).free then Dt K P s0 k y else 0) ≤ K.C₀ * lastU P t x := by
    rw [lastU, mul_sum]
    refine sum_le_sum fun k _ => ?_
    split_ifs
    · rw [mul_one]; exact last_Dt_le hB hs0 k y
    · simp
  calc lastInc K P s0 t x y ≤ K.βn n / n * (K.C₀ * (K.C₀ * lastU P t x)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hB.gs_le t ht) h1 ?_ hC)
          (div_nonneg (last_βn_nonneg K n) (Nat.cast_nonneg n))
        refine sum_nonneg fun k _ => ?_
        split_ifs
        exacts [last_Dt_nonneg K P s0 k y, le_rfl]
    _ = K.βn n * K.C₀ ^ 2 / n * lastU P t x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (last_βC K hn) (Nat.cast_nonneg n))
      (lastU_nonneg P t x)

theorem last_exp_sub (a b : ℝ) : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_pos b).le
  rw [← Real.exp_add, add_sub_cancel] at h
  linarith

/-- The weights grow in turn `t` at most by the growth of the exponent. -/
theorem lastE_step (hB : Basic K P T) (hn : 9 ≤ n) (hs0 : s0 ≤ T) (ht : t < T) (x y : Fin n) :
    lastE K P s0 (t + 1) x y - lastE K P s0 t x y ≤ lastInc K P s0 t x y := by
  have h := last_exp_sub (K.βn n * lastQ K P s0 t x y - K.B) (K.βn n * lastQ K P s0 (t + 1) x y - K.B)
  rw [sub_sub_sub_cancel_right, lastQ_step] at h
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_right (lastE_le hB hn hs0 (Nat.succ_le_of_lt ht) x y) (lastInc_nonneg K P s0 t x y)
  rwa [one_mul] at this

/-- The same with the second order term. -/
theorem lastE_step' (hB : Basic K P T) (hn : 9 ≤ n) (hs0 : s0 ≤ T) (ht : t < T) (x y : Fin n) :
    lastE K P s0 (t + 1) x y - lastE K P s0 t x y ≤
      lastE K P s0 t x y * lastInc K P s0 t x y + lastInc K P s0 t x y ^ 2 := by
  have h := last_exp_sub (K.βn n * lastQ K P s0 t x y - K.B) (K.βn n * lastQ K P s0 (t + 1) x y - K.B)
  rw [sub_sub_sub_cancel_right, lastQ_step] at h
  have := mul_le_mul_of_nonneg_right (lastE_step hB hn hs0 ht x y) (lastInc_nonneg K P s0 t x y)
  unfold lastE at this ⊢
  nlinarith

/-! ### The test -/

/-- The weights of the test: `e^{-B} W^{fr}` on the class `J`. -/
noncomputable def lastWt (K : Cst) (Z : Str) (P : Course (Pr n)) (s0 t : ℕ) (x : Fin n) (J : Fin Z.M) (y : Fin n) :
    ℝ :=
  if y ∈ clsSet K Z P s0 J then lastE K P s0 t x y else 0

/-- The test `F⁵`. -/
noncomputable def lastF5 (K : Cst) (Z : Str) (s0 : ℕ) (x : Fin n) (J : Fin Z.M) (P : Course (Pr n)) (t : ℕ)
    (k : Fin n) : ℝ :=
  lastG K P s0 t x (lastWt K Z P s0 t x J) k

theorem lastWt_nonneg (K : Cst) (Z : Str) (P : Course (Pr n)) (s0 t : ℕ) (x : Fin n) (J : Fin Z.M) (y : Fin n) :
    0 ≤ lastWt K Z P s0 t x J y := by
  unfold lastWt; split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem lastWt_mono (K : Cst) (Z : Str) (P : Course (Pr n)) (s0 : ℕ) {s t : ℕ} (h : s ≤ t) (x : Fin n)
    (J : Fin Z.M) (y : Fin n) : lastWt K Z P s0 s x J y ≤ lastWt K Z P s0 t x J y := by
  unfold lastWt; split_ifs
  exacts [lastE_mono K P s0 h x y, le_rfl]

theorem lastWt_le (hB : Basic K P T) (hn : 9 ≤ n) (hs0 : s0 ≤ T) (ht : t ≤ T) (x : Fin n) (J : Fin Z.M) (y : Fin n) :
    lastWt K Z P s0 t x J y ≤ 1 := by
  unfold lastWt; split_ifs
  exacts [lastE_le hB hn hs0 ht x y, zero_le_one]

theorem lastF5_abs_le (J : Fin Z.M) (P : Course (Pr n)) (t : ℕ) (k : Fin n) : |lastF5 K Z s0 x J P t k| ≤ 1 :=
  lastG_abs_le K P s0 t x (lastWt_nonneg K Z P s0 t x J) k

theorem lastF5_congr {J : Fin Z.M} (P P' : Course (Pr n)) (t : ℕ) (hs : s0 ≤ t) (h : ∀ s < t, P s = P' s) :
    lastF5 K Z s0 x J P t = lastF5 K Z s0 x J P' t := by
  funext k
  have h0 : ∀ s < s0, P s = P' s := fun s h' => h s (h'.trans_le hs)
  have : lastWt K Z P s0 t x J = lastWt K Z P' s0 t x J := by
    funext y
    simp only [lastWt, lastE, lastQ, last_clsSet_congr K Z h0, last_Dt_congr K h, last_Dt_congr K h0]
  rw [lastF5, lastF5, this, lastG_congr K hs h]

theorem lastF5_Vsum (hB : Basic K P T) (hn : 9 ≤ n) (hs0 : s0 ≤ T) (x : Fin n) (J : Fin Z.M) (ht : t ≤ T) :
    Vsum (Erdos778.boardEdges n) P (lastTest s0 x (lastF5 K Z s0 x J)) t ≤
      1 + K.B + 1 / K.Λ * (Θn n / K.q n) * (n / elln n) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hq := last_q_pos K hn0
  have hΛ := last_Λ_pos K
  have hBp := last_B_pos K
  have hΘ : 0 ≤ Θn n := pow_nonneg (Real.log_natCast_nonneg n) 5
  have hBU : ∀ s, 0 ≤ K.B / n * lastU P s x := fun s => mul_nonneg (by positivity) (lastU_nonneg P s x)
  have := last_Vsum (s0 := s0) (x := x) hB (lastF5_abs_le (K := K) (s0 := s0) (x := x) J P)
    (fun t => ∑ s ∈ range t, K.B / n * lastU P s x) (by positivity : 0 ≤ Θn n / (K.Λ * K.q n))
    (fun s _ => by rw [sum_range_succ]; linarith [hBU s])
    (fun s hs h0 k hk => by
      refine (lastG_step hB hn0 h0 hs hk (lastWt_nonneg K Z P s0 s x J) (lastWt_le hB hn hs0 hs.le x J)
        (d := K.B / n * lastU P s x) (fun y => sub_nonneg.2 (lastWt_mono K Z P s0 s.le_succ x J y))
        (fun y => ?_)).trans (le_of_eq ?_)
      · unfold lastWt
        split_ifs
        · exact (lastE_step hB hn hs0 hs x y).trans (lastInc_le hB hn hs0 hs x y)
        · rw [sub_zero]; exact hBU s
      · rw [sum_range_succ]; ring) ht
  have e : Θn n / (K.Λ * K.q n) * (n / elln n) = 1 / K.Λ * (Θn n / K.q n) * (n / elln n) := by
    field_simp
  have h2 : ∑ s ∈ range t, K.B / n * lastU P s x ≤ K.B := by
    rw [← mul_sum]
    calc _ ≤ K.B / n * n := mul_le_mul_of_nonneg_left
          (last_free_count hB ht (range t) (fun s hs => mem_range.1 hs) x) (by positivity)
      _ = K.B := by field_simp
  rw [range_zero, sum_empty] at this
  linarith

end TriangleGame
