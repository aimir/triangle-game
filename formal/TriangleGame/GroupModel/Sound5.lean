module

public import TriangleGame.GroupModel.Sound4

/-!
# Soundness of the checker, fifth part: the constants `ν`, `κ` and the bound for one pair
-/

@[expose] public section

namespace TriangleGame.GroupModel.Chk

open Set Filter Topology

/-- The unit of the checker. -/
local notation "U" => (1000000000000 : ℝ)

/-! ### `ν` -/

theorem kappa_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 0.085) :
    r * (65535 / 65536) ≤ r * (1 - Real.exp (-(1 / r))) := by
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  have h1 : (11.1 : ℝ) ≤ 1 / r := by
    rw [le_div_iff₀ hr]; nlinarith
  have h2 : Real.exp (-(1 / r)) ≤ 1 / 65536 := by
    have h3 : Real.exp (-(1 / r)) ≤ Real.exp (-(16 * Real.log 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have := Real.log_two_lt_d9
      norm_num at h1 this ⊢
      linarith
    refine h3.trans (le_of_eq ?_)
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log two_pos]
    norm_num
  linarith

/-- One piece of the integral, for a linear function `v` with slope `c > 0`. -/
theorem piece_integral {r c e₀ e₁ v₀ : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∫ s in e₀..e₁, max (1 - (v₀ + c * (s - e₀)) / r) 0
      = ((min (v₀ - r) 0) ^ 2 - (min (v₀ + c * (e₁ - e₀) - r) 0) ^ 2) / (2 * r * c) := by
  have hF : ∀ s : ℝ, HasDerivAt (fun s ↦ -(min (v₀ + c * (s - e₀) - r) 0) ^ 2 / (2 * r * c))
      (max (1 - (v₀ + c * (s - e₀)) / r) 0) s := by
    intro s
    have h1 : HasDerivAt (fun s ↦ v₀ + c * (s - e₀) - r) c s := by
      simpa using ((((hasDerivAt_id s).sub_const e₀).const_mul c).const_add v₀).sub_const r
    refine ((HasDerivAt.negPart_sq h1).fun_neg.div_const (2 * r * c)).congr_deriv ?_
    have h2 : max (1 - (v₀ + c * (s - e₀)) / r) 0 = -min (v₀ + c * (s - e₀) - r) 0 / r := by
      rcases le_total (v₀ + c * (s - e₀)) r with h3 | h3
      · have h4 : (v₀ + c * (s - e₀)) / r ≤ 1 := by rwa [div_le_one hr]
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
        field_simp
        ring
      · have h4 : 1 ≤ (v₀ + c * (s - e₀)) / r := by rwa [one_le_div hr]
        rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        simp
    rw [h2]
    field_simp
  have hcont : Continuous fun s ↦ max (1 - (v₀ + c * (s - e₀)) / r) 0 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
    (hcont.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, add_zero]
  ring

theorem nuPiece_sound {r e₀ e₁ v₀ v₁ : ℕ} (hr : 0 < r) (he : e₀ < e₁) (hv : v₀ < v₁) :
    ((min ((v₀ : ℝ) / U - (r : ℝ) / U) 0) ^ 2 - (min ((v₁ : ℝ) / U - (r : ℝ) / U) 0) ^ 2)
      / (2 * ((r : ℝ) / U) * ((((v₁ : ℝ) - v₀)) / (e₁ - e₀))) ≤ (nuPiece r e₀ e₁ v₀ v₁ : ℝ) / U := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have heR : (0 : ℝ) < (e₁ : ℝ) - e₀ := sub_pos.2 (by exact_mod_cast he)
  have hvR : (0 : ℝ) < (v₁ : ℝ) - v₀ := sub_pos.2 (by exact_mod_cast hv)
  have hdiv : ∀ a b : ℕ, 0 < b → (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
    intro a b hb
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_le_iff₀ hbR]
    have h4 : (a : ℝ) < ((a / b * b + b : ℕ) : ℝ) := by exact_mod_cast Nat.lt_div_mul_add hb
    push_cast at h4 ⊢
    linarith
  unfold nuPiece
  cases h1 : Nat.ble v₁ r with
  | true =>
    have h1 := Nat.le_of_ble_eq_true h1
    have h1R : (v₁ : ℝ) ≤ r := by exact_mod_cast h1
    have h0R : (v₀ : ℝ) ≤ r := by linarith
    rw [Bool.cond_true, min_eq_left (by rw [sub_nonpos]; gcongr),
      min_eq_left (by rw [sub_nonpos]; gcongr)]
    have h2 := hdiv ((e₁ - e₀) * (2 * r - (v₀ + v₁))) (2 * r) (by omega)
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) h2
    have h3 : v₀ + v₁ ≤ 2 * r := by omega
    push_cast [Nat.cast_sub he.le, Nat.cast_sub h3]
    field_simp
    ring
  | false =>
    rw [Bool.cond_false]
    have h1 : r < v₁ := by
      rw [← Bool.not_eq_true, Nat.ble_eq, not_le] at h1; exact h1
    have h1R : (r : ℝ) ≤ v₁ := by exact_mod_cast h1.le
    rw [min_eq_right (a := (v₁ : ℝ) / U - (r : ℝ) / U) (by rw [sub_nonneg]; gcongr)]
    cases h2 : Nat.ble v₀ r with
    | true =>
      have h2 := Nat.le_of_ble_eq_true h2
      have h2R : (v₀ : ℝ) ≤ r := by exact_mod_cast h2
      rw [Bool.cond_true, min_eq_left (by rw [sub_nonpos]; gcongr)]
      have h3 := hdiv ((r - v₀) * (r - v₀) * (e₁ - e₀)) (2 * r * (v₁ - v₀))
        (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hv))
      rw [le_div_iff₀ (by norm_num)]
      refine le_trans (le_of_eq ?_) h3
      push_cast [Nat.cast_sub he.le, Nat.cast_sub h2, Nat.cast_sub hv.le]
      field_simp
      ring
    | false =>
      have h2 : r < v₀ := by
        rw [← Bool.not_eq_true, Nat.ble_eq, not_le] at h2; exact h2
      have h2R : (r : ℝ) ≤ v₀ := by exact_mod_cast h2.le
      rw [Bool.cond_false, min_eq_right (by rw [sub_nonneg]; gcongr)]
      simp

theorem nuOk_sound {r ν : ℕ} (h : nuOk r ν = true) :
    0 < (r : ℝ) / U ∧ (r : ℝ) / U ≤ 0.085 ∧ Nfun ((r : ℝ) / U) 1 ≤ (ν : ℝ) / U := by
  unfold nuOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 : 0 < r := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h1R : (0 : ℝ) < r := by exact_mod_cast h1
  have hr : 0 < (r : ℝ) / U := by positivity
  have h2R : (r : ℝ) ≤ 85000000000 := by exact_mod_cast h2
  have hr1 : (r : ℝ) / U ≤ 0.085 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  refine ⟨hr, hr1, ?_⟩
  have k1 := nuPiece_sound (r := r) (e₀ := 0) (e₁ := 10000000000) (v₀ := 0) (v₁ := 3600000000)
    h1 (by norm_num) (by norm_num)
  have k2 := nuPiece_sound (r := r) (e₀ := 10000000000) (e₁ := 50000000000) (v₀ := 3600000000)
    (v₁ := 23500000000) h1 (by norm_num) (by norm_num)
  have k3 := nuPiece_sound (r := r) (e₀ := 50000000000) (e₁ := 100000000000) (v₀ := 23500000000)
    (v₁ := 50000000000) h1 (by norm_num) (by norm_num)
  have k4 := nuPiece_sound (r := r) (e₀ := 100000000000) (e₁ := 150000000000) (v₀ := 50000000000)
    (v₁ := 70000000000) h1 (by norm_num) (by norm_num)
  have k5 := nuPiece_sound (r := r) (e₀ := 150000000000) (e₁ := 200000000000) (v₀ := 70000000000)
    (v₁ := 85000000000) h1 (by norm_num) (by norm_num)
  generalize nuPiece r 0 10000000000 0 3600000000 = n1 at *
  generalize nuPiece r 10000000000 50000000000 3600000000 23500000000 = n2 at *
  generalize nuPiece r 50000000000 100000000000 23500000000 50000000000 = n3 at *
  generalize nuPiece r 100000000000 150000000000 50000000000 70000000000 = n4 at *
  generalize nuPiece r 150000000000 200000000000 70000000000 85000000000 = n5 at *
  have h3R : 2 * ((n1 : ℝ) + n2 + n3 + n4 + n5) ≤ ν := by
    have : ((2 * (n1 + n2 + n3 + n4 + n5) : ℕ) : ℝ) ≤ ν := by exact_mod_cast h3
    push_cast at this; exact this
  generalize (r : ℝ) / U = ρ at *
  -- the integral as twice the integral over `[0, 1/2]`
  have hc := Nfun_integrand_cont ρ
  have hi := fun a b ↦ hc.intervalIntegrable (μ := MeasureTheory.volume) a b
  have e1 : Nfun ρ 1 = 2 * ∫ s in (0:ℝ)..(1/2), max (1 - rlow s / ρ) 0 := by
    have e2 : ∫ s in (1/2:ℝ)..1, max (1 - rlow s / ρ) 0
        = ∫ s in (0:ℝ)..(1/2), max (1 - rlow s / ρ) 0 := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1/2)
        (fun s ↦ max (1 - rlow s / ρ) 0) 1
      have e3 : ∀ s, rlow (1 - s) = rlow s := fun s ↦ by
        unfold rlow; rw [sub_sub_cancel, min_comm]
      simp only [e3] at this
      rw [this]; norm_num
    unfold Nfun
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) 1), e2]
    ring
  have e2 : ∫ s in (0:ℝ)..(1/2), max (1 - rlow s / ρ) 0
      = (∫ s in (0:ℝ)..0.01, max (1 - rlow s / ρ) 0) + (∫ s in (0.01:ℝ)..0.05, max (1 - rlow s / ρ) 0)
      + (∫ s in (0.05:ℝ)..0.1, max (1 - rlow s / ρ) 0) + (∫ s in (0.1:ℝ)..0.15, max (1 - rlow s / ρ) 0)
      + (∫ s in (0.15:ℝ)..0.2, max (1 - rlow s / ρ) 0)
      + (∫ s in (0.2:ℝ)..(1/2), max (1 - rlow s / ρ) 0) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have p1 : ∫ s in (0:ℝ)..0.01, max (1 - rlow s / ρ) 0
      = ∫ s in (0:ℝ)..0.01, max (1 - (0 + 0.36 * (s - 0)) / ρ) 0 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    beta_reduce
    rw [rlow_left (by linarith [hs.2]), eta_p1 hs.2]
    congr 3; ring
  have p2 : ∫ s in (0.01:ℝ)..0.05, max (1 - rlow s / ρ) 0
      = ∫ s in (0.01:ℝ)..0.05, max (1 - (0.0036 + 0.4975 * (s - 0.01)) / ρ) 0 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    rw [rlow_left (by linarith [hs.2]), eta_p2 hs.1 hs.2]
  have p3 : ∫ s in (0.05:ℝ)..0.1, max (1 - rlow s / ρ) 0
      = ∫ s in (0.05:ℝ)..0.1, max (1 - (0.0235 + 0.53 * (s - 0.05)) / ρ) 0 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    rw [rlow_left (by linarith [hs.2]), eta_p3 hs.1 hs.2]
  have p4 : ∫ s in (0.1:ℝ)..0.15, max (1 - rlow s / ρ) 0
      = ∫ s in (0.1:ℝ)..0.15, max (1 - (0.05 + 0.4 * (s - 0.1)) / ρ) 0 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    rw [rlow_left (by linarith [hs.2]), eta_p4 hs.1 hs.2]
  have p5 : ∫ s in (0.15:ℝ)..0.2, max (1 - rlow s / ρ) 0
      = ∫ s in (0.15:ℝ)..0.2, max (1 - (0.07 + 0.3 * (s - 0.15)) / ρ) 0 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    rw [rlow_left (by linarith [hs.2]), eta_p5 hs.1 hs.2]
  have p6 : ∫ s in (0.2:ℝ)..(1/2), max (1 - rlow s / ρ) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0)]
    · simp
    · intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      beta_reduce
      rw [rlow_left hs.2, eta_p6 hs.1]
      refine max_eq_right ?_
      rw [sub_nonpos, le_div_iff₀ hr]
      linarith
  rw [piece_integral hr (by norm_num)] at p1 p2 p3 p4 p5
  norm_num at k1 k2 k3 k4 k5 p1 p2 p3 p4 p5 p6 e2
  rw [e1, le_div_iff₀ (by norm_num)]
  norm_num
  rw [e2, p1, p2, p3, p4, p5, p6]
  have h4 : ∀ {x : ℝ} {n : ℕ}, x ≤ (n : ℝ) / U → x * U ≤ n := fun h ↦ by
    rwa [le_div_iff₀ (by norm_num)] at h
  have k1 := h4 k1
  have k2 := h4 k2
  have k3 := h4 k3
  have k4 := h4 k4
  have k5 := h4 k5
  linarith

end TriangleGame.GroupModel.Chk
