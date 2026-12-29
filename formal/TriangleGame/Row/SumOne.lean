module

public import TriangleGame.Row.SumSide
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The bound for one half of the threats (Appendix `A:dual`, Steps 1-3)
-/

@[expose] public section

open MeasureTheory Set

namespace TriangleGame.Row.SumUp

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : Ω → ℝ} {r : Row Ω}

/-- The pointwise inequality behind the sum: the integrand at the level `t` with `ρ = ρ_t`, `c = θ_t C_t`,
`g` the share of the partner, `σ` and `w` the numbers of the partner in `KindBound`. -/
theorem integrand_le {s : Side} (cs : s.Cond) {t ρ g g' c w σ : ℝ} (ht : 0 ≤ t)
    (hρ : 0 ≤ ρ) (h0 : 0 ≤ g) (h : g ≤ g') (h1 : g' ≤ 1) (hc : 0 ≤ c)
    (hd : 0 ≤ t - 1 + ρ + c) (hb : s.br t ρ g' - 2 * ρ * w ≤ σ) :
    g ≤ (1 - 2 * s.al * (1 - t) - (s.K - s.al) * (t * (1 - t))) + s.al * (2 * ρ) + s.al * (2 * c)
      - (s.om + s.l / √6) * (2 * (t - 1 + ρ + c)) - s.al1 * (2 * c) + s.al1 * (2 * (c * g))
      - s.ga * Real.negMulLog g + 2 * ρ * w + σ := by
  have h2 := br_mono cs ht hρ h0 h h1
  have h3 := waste_term cs h0 hc hd
  have h4 : s.br t ρ g ≤ σ + 2 * ρ * w := by linarith
  simp only [Side.br, Side.N] at h4
  simp only [Side.sg] at h3 h4
  linarith

theorem integral_poly (X al ka : ℝ) :
    ∫ t in (0 : ℝ)..X, (1 - 2 * al * (1 - t) - ka * (t * (1 - t))) =
      X - al * (2 * X - X ^ 2) - ka * (X ^ 2 / 2 - X ^ 3 / 3) := by
  have h : ∀ t ∈ uIcc 0 X, HasDerivAt
      (fun t : ℝ => t - al * (2 * t - t ^ 2) - ka * (t ^ 2 / 2 - t ^ 3 / 3))
      (1 - 2 * al * (1 - t) - ka * (t * (1 - t))) t := fun t _ => by
    have h1 := hasDerivAt_id' t
    have h2 := hasDerivAt_pow 2 t
    have h3 := hasDerivAt_pow 3 t
    have := (h1.sub (((h1.const_mul 2).sub h2).const_mul al)).sub
      (((h2.div_const 2).sub (h3.div_const 3)).const_mul ka)
    refine this.congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

section comb

variable {x : ℝ} {P R1 R2 R3 R4 R5 R6 R7 : ℝ → ℝ} (a1 a2 a3 a4 a5 a6 : ℝ)

theorem nice_comb (hP : Nice x P) (h1 : Nice x R1) (h2 : Nice x R2) (h3 : Nice x R3)
    (h4 : Nice x R4) (h5 : Nice x R5) (h6 : Nice x R6) (h7 : Nice x R7) :
    Nice x fun t => P t + a1 * R1 t + a2 * R2 t - a3 * R3 t - a4 * R2 t + a5 * R4 t - a6 * R5 t
      + R6 t + R7 t :=
  (((((((hP.add ((Nice.const a1).mul h1)).add ((Nice.const a2).mul h2)).sub
    ((Nice.const a3).mul h3)).sub ((Nice.const a4).mul h2)).add ((Nice.const a5).mul h4)).sub
    ((Nice.const a6).mul h5)).add h6).add h7

theorem integral_comb (hx : x ∈ Icc 0 x) (hP : Nice x P) (h1 : Nice x R1) (h2 : Nice x R2)
    (h3 : Nice x R3) (h4 : Nice x R4) (h5 : Nice x R5) (h6 : Nice x R6) (h7 : Nice x R7) :
    ∫ t in (0 : ℝ)..x, (P t + a1 * R1 t + a2 * R2 t - a3 * R3 t - a4 * R2 t + a5 * R4 t - a6 * R5 t
      + R6 t + R7 t) =
      (∫ t in (0 : ℝ)..x, P t) + a1 * (∫ t in (0 : ℝ)..x, R1 t) + a2 * (∫ t in (0 : ℝ)..x, R2 t)
      - a3 * (∫ t in (0 : ℝ)..x, R3 t) - a4 * (∫ t in (0 : ℝ)..x, R2 t)
      + a5 * (∫ t in (0 : ℝ)..x, R4 t) - a6 * (∫ t in (0 : ℝ)..x, R5 t)
      + (∫ t in (0 : ℝ)..x, R6 t) + ∫ t in (0 : ℝ)..x, R7 t := by
  have k1 := hP.add ((Nice.const a1).mul h1)
  have k2 := k1.add ((Nice.const a2).mul h2)
  have k3 := k2.sub ((Nice.const a3).mul h3)
  have k4 := k3.sub ((Nice.const a4).mul h2)
  have k5 := k4.add ((Nice.const a5).mul h4)
  have k6 := k5.sub ((Nice.const a6).mul h5)
  have k7 := k6.add h6
  rw [intervalIntegral.integral_add (k7.ii hx) (h7.ii hx),
    intervalIntegral.integral_add (k6.ii hx) (h6.ii hx),
    intervalIntegral.integral_sub (k5.ii hx) (((Nice.const a6).mul h5).ii hx),
    intervalIntegral.integral_add (k4.ii hx) (((Nice.const a5).mul h4).ii hx),
    intervalIntegral.integral_sub (k3.ii hx) (((Nice.const a4).mul h2).ii hx),
    intervalIntegral.integral_sub (k2.ii hx) (((Nice.const a3).mul h3).ii hx),
    intervalIntegral.integral_add (k1.ii hx) (((Nice.const a2).mul h2).ii hx),
    intervalIntegral.integral_add (hP.ii hx) (((Nice.const a1).mul h1).ii hx)]
  simp only [intervalIntegral.integral_const_mul]

end comb

/-- One half of the threats: `⟨D_a, g⟩` is at most `Φ_a(x)` plus a sum over the kinds. Here `q` and `g` are the
numbers `D` and `H` of the other row, and `g'` is the number `f + ε` of the other row. -/
theorem sum_one_side (hm : ∀ ω, 0 < m ω) (h1 : ∑ ω, m ω = 1) (hr : r.IsRow hfun m)
    {q g g' : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hg0 : ∀ ω, 0 ≤ g ω) (hgg : ∀ ω, g ω ≤ g' ω)
    (hg1 : ∀ ω, g' ω ≤ 1)
    (hc : ∀ t ∈ Ico 0 r.x, g (r.k t) * (2 * ip m q (r.E t)) ≤ Real.negMulLog (g (r.k t)))
    {s : Side} (cs : s.Cond) :
    ∃ U V : Ω → ℝ, (∀ ω, 0 ≤ V ω ∧ V ω ≤ U ω ∧ r.fn m ω ≤ Real.exp (-U ω)) ∧
      ∀ w σ : Ω → ℝ, (∀ ω, ∀ t ρ : ℝ, 0 ≤ t → t ≤ 1 → hfun t ≤ ρ → ρ ≤ 1 →
          s.br t ρ (g' ω) - 2 * ρ * w ω ≤ σ ω) →
        ip m (r.D m r.x) g ≤ s.Phi r.x +
          ∑ ω, m ω * (s.rest (w ω) (q ω) (r.fn m ω) (U ω) (V ω) + r.D m r.x ω * σ ω) := by
  have hv : r.Valid hfun m := hr.toValid
  have hx : r.x ∈ Icc 0 r.x := ⟨hv.x_nonneg, le_rfl⟩
  have hgle : ∀ ω, g ω ≤ 1 := fun ω => (hgg ω).trans (hg1 ω)
  have ng := nice_comp hv.meas_k r.x g
  have nL := nice_comp hv.meas_k r.x fun ω => Real.negMulLog (g ω)
  have nth := hv.nice_th
  set l : ℝ → ℝ := fun t => r.th m t * g (r.k t) with hl
  have nl : Nice r.x l := nth.mul ng
  have hl0 : ∀ t, 0 ≤ l t := fun t => mul_nonneg (th_nonneg t) (hg0 _)
  have hlth : ∀ t, l t ≤ r.th m t := fun t =>
    (mul_le_mul_of_nonneg_left (hgle _) (th_nonneg t)).trans (mul_one _).le
  have hlg : ∀ t, l t ≤ g (r.k t) := fun t =>
    (mul_le_mul_of_nonneg_right (th_le_one t) (hg0 _)).trans (one_mul _).le
  have hl1 : ∀ t, l t ≤ 1 := fun t => (hlg t).trans (hgle _)
  -- the numbers `c` and `c - c_0` of the text
  set c : Ω → ℝ := r.cl (r.th m) r.x with hcdef
  set c1 : Ω → ℝ := r.cl l r.x with hc1def
  have ec : ∀ ω, Real.exp (-∫ s in (0 : ℝ)..r.x, 2 * r.th m s * r.E s ω) ≤ 1 - c ω :=
    exp_le_cl hm hv nth th_nonneg th_le_one
  have ec1 : ∀ ω, Real.exp (-∫ s in (0 : ℝ)..r.x, 2 * l s * r.E s ω) ≤ 1 - c1 ω :=
    exp_le_cl hm hv nl hl0 hl1
  have pc : ∀ ω, 0 < 1 - c ω := fun ω => (Real.exp_pos _).trans_le (ec ω)
  have pc1 : ∀ ω, 0 < 1 - c1 ω := fun ω => (Real.exp_pos _).trans_le (ec1 ω)
  have c1c : ∀ ω, c1 ω ≤ c ω := fun ω => cl_mono hv nl nth hlth hx ω
  have c10 : ∀ ω, 0 ≤ c1 ω := fun ω => cl_nonneg hv hl0 hx ω
  have eU : ∀ ω, Real.exp (- -Real.log (1 - c ω)) = 1 - c ω := fun ω => by
    rw [neg_neg, Real.exp_log (pc ω)]
  have eV : ∀ ω, Real.exp (- -Real.log (1 - c1 ω)) = 1 - c1 ω := fun ω => by
    rw [neg_neg, Real.exp_log (pc1 ω)]
  have hV0 : ∀ ω, 0 ≤ -Real.log (1 - c1 ω) := fun ω =>
    neg_nonneg.2 (Real.log_nonpos (pc1 ω).le (by linarith [c10 ω]))
  have hVU : ∀ ω, -Real.log (1 - c1 ω) ≤ -Real.log (1 - c ω) := fun ω =>
    neg_le_neg (Real.log_le_log (pc ω) (by linarith [c1c ω]))
  have hfn : ∀ ω, r.fn m ω = 1 - r.free hfun m r.x ω - c ω := fun ω => rfl
  have hUu : ∀ ω, -Real.log (1 - c ω) ≤ r.u ω := fun ω => by
    have h2 := (Real.le_log_iff_exp_le (pc ω)).2 (ec ω)
    have h3 : ∫ s in (0 : ℝ)..r.x, 2 * r.th m s * r.E s ω ≤ r.u ω := by
      refine intervalIntegral.integral_mono_on hv.x_nonneg
        ((((Nice.const 2).mul nth).mul (hv.nice_E ω)).ii hx)
        (((Nice.const 2).mul (hv.nice_E ω)).ii hx) fun t _ => ?_
      exact mul_le_mul_of_nonneg_right (by linarith [th_le_one (m := m) (r := r) t])
        (hv.E_nonneg t ω)
    linarith
  have hVv : ∀ ω, -Real.log (1 - c1 ω) ≤ ∫ t in (0 : ℝ)..r.x, 2 * g (r.k t) * r.E t ω := fun ω => by
    have h2 := (Real.le_log_iff_exp_le (pc1 ω)).2 (ec1 ω)
    have h3 : ∫ s in (0 : ℝ)..r.x, 2 * l s * r.E s ω ≤ ∫ t in (0 : ℝ)..r.x, 2 * g (r.k t) * r.E t ω := by
      refine intervalIntegral.integral_mono_on hv.x_nonneg
        ((((Nice.const 2).mul nl).mul (hv.nice_E ω)).ii hx)
        ((((Nice.const 2).mul ng).mul (hv.nice_E ω)).ii hx) fun t _ => ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hlg t]) (hv.E_nonneg t ω)
    linarith
  refine ⟨fun ω => -Real.log (1 - c ω), fun ω => -Real.log (1 - c1 ω), fun ω => ⟨hV0 ω, hVU ω, ?_⟩,
    fun w σ hb => ?_⟩
  · rw [eU, hfn]; linarith [free_nonneg hm hv hx ω]
  -- the signs of the multipliers
  have om0 : (0 : ℝ) ≤ s.om := by exact_mod_cast cs.om_nonneg
  have ga0 : (0 : ℝ) ≤ s.ga := by exact_mod_cast cs.ga_nonneg
  have l0 : (0 : ℝ) ≤ s.l := by exact_mod_cast cs.l_nonneg
  have z0 : (0 : ℝ) < s.z := by exact_mod_cast cs.z_pos
  -- the four facts
  have F3 : ∑ ω, m ω * max (s.z * -Real.log (1 - c ω) - 7 * (s.z : ℝ) ^ 2) 0 ≤ r.waste m := by
    refine le_trans (Finset.sum_le_sum fun ω _ => ?_) (pay' hm h1 hr z0)
    exact mul_le_mul_of_nonneg_left (max_le_max
      (by linarith [mul_le_mul_of_nonneg_left (hUu ω) z0.le]) le_rfl) (hm ω).le
  have F2 : ∑ ω, m ω * -Real.log (1 - c ω) ≤ 2 * r.x - (r.x ^ 2 - r.waste m) / √6 :=
    le_trans (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hUu ω) (hm ω).le)
      (mean_u_le hm h1 hr)
  have F4 : ∑ ω, m ω * (q ω * -Real.log (1 - c1 ω)) ≤
      ∫ t in (0 : ℝ)..r.x, Real.negMulLog (g (r.k t)) := by
    have nE : ∀ ω, Nice r.x fun t => m ω * q ω * (2 * g (r.k t) * r.E t ω) := fun ω =>
      (Nice.const _).mul (((Nice.const 2).mul ng).mul (hv.nice_E ω))
    calc ∑ ω, m ω * (q ω * -Real.log (1 - c1 ω))
        ≤ ∑ ω, m ω * (q ω * ∫ t in (0 : ℝ)..r.x, 2 * g (r.k t) * r.E t ω) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hVv ω) (hq ω)) (hm ω).le
      _ = ∫ t in (0 : ℝ)..r.x, ∑ ω, m ω * q ω * (2 * g (r.k t) * r.E t ω) := by
          rw [intervalIntegral.integral_finsetSum fun ω _ => (nE ω).ii hx]
          simp only [intervalIntegral.integral_const_mul, mul_assoc]
      _ ≤ ∫ t in (0 : ℝ)..r.x, Real.negMulLog (g (r.k t)) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hv.x_nonneg
            ((Nice.sum _ nE).ii hx) (nL.ii hx) fun t ht => ?_
          refine le_trans (le_of_eq ?_) (hc t ⟨ht.1.le, ht.2⟩)
          simp only [ip, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by ring
  -- the sums as integrals
  have nρ := hv.nice_rho
  have nC : Nice r.x fun t => r.th m t * r.C m t := nth.mul hv.nice_C
  have I1 : ∑ ω, m ω * r.free hfun m r.x ω = ∫ t in (0 : ℝ)..r.x, 2 * r.rho hfun m t := by
    simpa using sum_free hm hv fun _ => 1
  have I2 : ∑ ω, m ω * c ω = ∫ t in (0 : ℝ)..r.x, 2 * (r.th m t * r.C m t) := sum_cl hv nth
  have I3 : ∑ ω, m ω * c1 ω = ∫ t in (0 : ℝ)..r.x, 2 * (r.th m t * r.C m t * g (r.k t)) := by
    rw [hc1def, sum_cl hv nl]
    exact intervalIntegral.integral_congr fun t _ => by simp only [hl]; ring
  have I4 := sum_free hm hv w
  have I5 : ∑ ω, m ω * (r.D m r.x ω * σ ω) = ∫ t in (0 : ℝ)..r.x, σ (r.k t) := ip_D hm hv σ
  have I6 : r.waste m = ∫ t in (0 : ℝ)..r.x,
      2 * (t - 1 + r.rho hfun m t + r.th m t * r.C m t) := by
    rw [waste, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hv.x_nonneg] at ht
    simp only [th_mul_C hm hv ht]; ring
  have I7 := integral_poly r.x s.al (s.K - s.al)
  -- the inequality between the integrands
  have n1 : Nice r.x fun t => 1 - 2 * (s.al : ℝ) * (1 - t) - (s.K - s.al) * (t * (1 - t)) :=
    Nice.of_continuous (by fun_prop)
  have n2 : Nice r.x fun t => 2 * r.rho hfun m t := (Nice.const 2).mul nρ
  have n3 : Nice r.x fun t => 2 * (r.th m t * r.C m t) := (Nice.const 2).mul nC
  have n4 : Nice r.x fun t => 2 * (t - 1 + r.rho hfun m t + r.th m t * r.C m t) :=
    (Nice.const 2).mul (((Nice.of_continuous (by fun_prop)).add nρ).add nC)
  have n5 : Nice r.x fun t => 2 * (r.th m t * r.C m t * g (r.k t)) :=
    (Nice.const 2).mul (nC.mul ng)
  have n6 : Nice r.x fun t => 2 * r.rho hfun m t * w (r.k t) :=
    n2.mul (nice_comp hv.meas_k r.x w)
  have n7 := nice_comp hv.meas_k r.x σ
  have key : ∫ t in (0 : ℝ)..r.x, g (r.k t) ≤ _ :=
    intervalIntegral.integral_mono_on hv.x_nonneg (ng.ii hx)
      ((nice_comb _ _ _ _ _ _ n1 n2 n3 n4 n5 nL n6 n7).ii hx) fun t ht => by
        have ht1 := ht.2.trans hv.x_le_one
        have hρ := rho_mem hm hv ht
        have h2 := th_mul_C hm hv ht
        refine integrand_le cs ht.1 ((hfun_nonneg ht.1 ht1).trans hρ.1) (hg0 _) (hgg _) (hg1 _)
          (mul_nonneg (th_nonneg t) (C_nonneg hm hv t)) ?_ (hb (r.k t) t _ ht.1 ht1 hρ.1 hρ.2)
        linarith [A_le hm hv ht.1]
  rw [integral_comb _ _ _ _ _ _ hx n1 n2 n3 n4 n5 nL n6 n7, I7, ← I1, ← I2, ← I6, ← I3, ← I4,
    ← I5] at key
  have hsum : ∑ ω, m ω * (s.rest (w ω) (q ω) (r.fn m ω) (-Real.log (1 - c ω)) (-Real.log (1 - c1 ω))
      + r.D m r.x ω * σ ω) =
      s.al * ∑ ω, m ω * r.free hfun m r.x ω + s.al * ∑ ω, m ω * c ω
      - s.om * ∑ ω, m ω * max (s.z * -Real.log (1 - c ω) - 7 * (s.z : ℝ) ^ 2) 0
      - s.l * ∑ ω, m ω * -Real.log (1 - c ω)
      - s.al1 * ∑ ω, m ω * c ω + s.al1 * ∑ ω, m ω * c1 ω
      - s.ga * ∑ ω, m ω * (q ω * -Real.log (1 - c1 ω))
      + ∑ ω, m ω * (w ω * r.free hfun m r.x ω) + ∑ ω, m ω * (r.D m r.x ω * σ ω) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Side.rest, eU, eV, hfn]
    ring
  have G3 := mul_le_mul_of_nonneg_left F3 om0
  have G2 := mul_le_mul_of_nonneg_left F2 l0
  have G4 := mul_le_mul_of_nonneg_left F4 ga0
  rw [hsum, ip_D hm hv g, Side.Phi]
  have e1 : (s.om + s.l / √6) * r.waste m = s.om * r.waste m + s.l * (r.waste m / √6) := by ring
  have e2 : (s.l : ℝ) * (2 * r.x - (r.x ^ 2 - r.waste m) / √6) =
    s.l * (2 * r.x - r.x ^ 2 / √6) + s.l * (r.waste m / √6) := by ring
  rw [e1] at key
  rw [e2] at G2
  linarith

end TriangleGame.Row.SumUp
