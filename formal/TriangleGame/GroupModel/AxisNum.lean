module

public import TriangleGame.GroupModel.Axis

/-!
# Near the axes: the numbers

The explicit lower bound `axF` for `(1 - S) / e` with free multipliers, and the choice of the
multipliers on six boxes.
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology

/-- Lower bound for `(1 - S_{ab}) / e` if `1 - x_a = d e`, `x_b = b e` and the waste is `θ d² e²`. -/
noncomputable def axF (E ℓ μ1 K r0 μ2 μ3 d b θ : ℝ) : ℝ :=
  d - 1 / 256 * (b ^ 2 / 2 + d ^ 2 * (1 - θ))
    + E * (1 + ℓ - 1 / (2 * μ1)) * (b - d ^ 2 * (1 - θ) / (2 * r0) - r0 / 0.72)
    - (E * μ1 + μ2) / 2 * (θ * d ^ 2 / (K * (65535 / 65536)))
    - (E + μ3 / 2) * (K / 0.36)
    - 1 / 256 * ((1 / μ2 + 1 / μ3) / 2 * (d ^ 2 + b ^ 2))

/-- The conditions for the multipliers. -/
structure AxOk (E ℓ μ1 K r0 μ2 μ3 : ℝ) : Prop where
  hE : 0 ≤ E
  tangent : ∀ u, 1 - Real.exp (-u) ≤ 1 - E * (1 + ℓ) + E * u
  h1 : 0 < μ1
  hg : 1 / (2 * μ1) ≤ 1 + ℓ
  hK : 0 < K
  hK1 : K ≤ 9 / 10
  hr : 0 < r0
  h2 : 0 < μ2
  h3 : 0 < μ3

theorem tangent_of_log {E ℓ : ℝ} (hE : 0 < E) (hℓ : ℓ ≤ -Real.log E) (u : ℝ) :
    1 - Real.exp (-u) ≤ 1 - E * (1 + ℓ) + E * u := by
  have h1 : Real.exp (-u) = E * Real.exp (-Real.log E - u) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log E), Real.exp_log hE, ← mul_assoc,
      mul_inv_cancel₀ hE.ne', one_mul]
  have h2 := Real.add_one_le_exp (-Real.log E - u)
  have h3 := mul_le_mul_of_nonneg_left (by linarith : 1 + ℓ - u ≤ Real.exp (-Real.log E - u)) hE.le
  rw [h1]
  linarith

theorem concave_ge {A B C M l u x : ℝ} (hC : 0 ≤ C) (h1 : l ≤ x) (h2 : x ≤ u)
    (hl : M ≤ A + B * l - C * l ^ 2) (hu : M ≤ A + B * u - C * u ^ 2) :
    M ≤ A + B * x - C * x ^ 2 := by
  rcases (h1.trans h2).eq_or_lt with h | h
  · have : x = l := le_antisymm (h ▸ h2) h1
    rwa [this]
  · have e1 : (u - l) * (A + B * x - C * x ^ 2 - M) = (u - x) * (A + B * l - C * l ^ 2 - M)
        + (x - l) * (A + B * u - C * u ^ 2 - M) + C * ((u - l) * ((x - l) * (u - x))) := by ring
    have e2 : 0 ≤ (u - l) * (A + B * x - C * x ^ 2 - M) := by
      rw [e1]
      have k1 : 0 ≤ u - x := by linarith
      have k2 : 0 ≤ x - l := by linarith
      have k3 : 0 ≤ u - l := by linarith
      exact add_nonneg (add_nonneg (mul_nonneg k1 (by linarith)) (mul_nonneg k2 (by linarith)))
        (mul_nonneg hC (mul_nonneg k3 (mul_nonneg k2 k1)))
    have := nonneg_of_mul_nonneg_right e2 (by linarith : 0 < u - l)
    linarith

/-- On a box the bound is smallest at a corner. -/
theorem axF_corner {E ℓ μ1 K r0 μ2 μ3 : ℝ} (ok : AxOk E ℓ μ1 K r0 μ2 μ3)
    {M d1 d2 b1 b2 t1 t2 d b θ : ℝ} (ht1 : 0 ≤ t1) (ht2 : t2 ≤ 1)
    (hd : d ∈ Icc d1 d2) (hb : b ∈ Icc b1 b2) (hθ : θ ∈ Icc t1 t2)
    (h111 : M ≤ axF E ℓ μ1 K r0 μ2 μ3 d1 b1 t1) (h112 : M ≤ axF E ℓ μ1 K r0 μ2 μ3 d1 b1 t2)
    (h121 : M ≤ axF E ℓ μ1 K r0 μ2 μ3 d1 b2 t1) (h122 : M ≤ axF E ℓ μ1 K r0 μ2 μ3 d1 b2 t2)
    (h211 : M ≤ axF E ℓ μ1 K r0 μ2 μ3 d2 b1 t1) (h212 : M ≤ axF E ℓ μ1 K r0 μ2 μ3 d2 b1 t2)
    (h221 : M ≤ axF E ℓ μ1 K r0 μ2 μ3 d2 b2 t1) (h222 : M ≤ axF E ℓ μ1 K r0 μ2 μ3 d2 b2 t2) :
    M ≤ axF E ℓ μ1 K r0 μ2 μ3 d b θ := by
  obtain ⟨hE, _, h1, hg, hK, _, hr, h2, h3⟩ := ok
  have hg0 : 0 ≤ E * (1 + ℓ - 1 / (2 * μ1)) := mul_nonneg hE (by linarith)
  set g := E * (1 + ℓ - 1 / (2 * μ1)) with hgdef
  have hθ0 : 0 ≤ θ := ht1.trans hθ.1
  have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
  -- the variable `θ`
  have st : ∀ d b, M ≤ axF E ℓ μ1 K r0 μ2 μ3 d b t1 → M ≤ axF E ℓ μ1 K r0 μ2 μ3 d b t2 →
      M ≤ axF E ℓ μ1 K r0 μ2 μ3 d b θ := by
    intro d b k1 k2
    have e : ∀ t, axF E ℓ μ1 K r0 μ2 μ3 d b t = axF E ℓ μ1 K r0 μ2 μ3 d b 0
        + (1 / 256 * d ^ 2 + g * (d ^ 2 / (2 * r0))
          - (E * μ1 + μ2) / 2 * (d ^ 2 / (K * (65535 / 65536)))) * t - 0 * t ^ 2 := by
      intro t; rw [hgdef]; unfold axF; ring
    rw [e] at k1 k2 ⊢
    exact concave_ge le_rfl hθ.1 hθ.2 k1 k2
  -- the variable `b`
  have sb : ∀ d, M ≤ axF E ℓ μ1 K r0 μ2 μ3 d b1 θ → M ≤ axF E ℓ μ1 K r0 μ2 μ3 d b2 θ →
      M ≤ axF E ℓ μ1 K r0 μ2 μ3 d b θ := by
    intro d k1 k2
    have e : ∀ t, axF E ℓ μ1 K r0 μ2 μ3 d t θ = axF E ℓ μ1 K r0 μ2 μ3 d 0 θ
        + g * t - (1 / 512 + 1 / 256 * ((1 / μ2 + 1 / μ3) / 2)) * t ^ 2 := by
      intro t; rw [hgdef]; unfold axF; ring
    rw [e] at k1 k2 ⊢
    exact concave_ge (by positivity) hb.1 hb.2 k1 k2
  -- the variable `d`
  have sd : M ≤ axF E ℓ μ1 K r0 μ2 μ3 d1 b θ → M ≤ axF E ℓ μ1 K r0 μ2 μ3 d2 b θ →
      M ≤ axF E ℓ μ1 K r0 μ2 μ3 d b θ := by
    intro k1 k2
    have e : ∀ t, axF E ℓ μ1 K r0 μ2 μ3 t b θ = axF E ℓ μ1 K r0 μ2 μ3 0 b θ
        + 1 * t - (1 / 256 * (1 - θ) + g * ((1 - θ) / (2 * r0))
          + (E * μ1 + μ2) / 2 * (θ / (K * (65535 / 65536)))
          + 1 / 256 * ((1 / μ2 + 1 / μ3) / 2)) * t ^ 2 := by
      intro t; rw [hgdef]; unfold axF; ring
    rw [e] at k1 k2 ⊢
    exact concave_ge (by positivity) hd.1 hd.2 k1 k2
  exact sd (sb d1 (st _ _ h111 h112) (st _ _ h121 h122))
    (sb d2 (st _ _ h211 h212) (st _ _ h221 h222))

theorem tan0 (u : ℝ) : 1 - Real.exp (-u) ≤ 1 - 0 * (1 + 0) + 0 * u := by
  have := Real.exp_pos (-u)
  linarith

theorem tan2 (u : ℝ) : 1 - Real.exp (-u) ≤ 1 - 1 / 2 * (1 + 6931 / 10000) + 1 / 2 * u :=
  tangent_of_log (by norm_num) (by
    have := Real.log_two_gt_d9
    rw [one_div, Real.log_inv, neg_neg]; norm_num at this ⊢; linarith) u

theorem tan4 (u : ℝ) : 1 - Real.exp (-u) ≤ 1 - 1 / 4 * (1 + 13862 / 10000) + 1 / 4 * u :=
  tangent_of_log (by norm_num) (by
    have := Real.log_two_gt_d9
    rw [one_div, Real.log_inv, neg_neg, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at this ⊢; linarith) u

/-- The piece `b = 1`. -/
theorem axF_ge_b {d θ : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (hθ : θ ∈ Icc (0:ℝ) 1) :
    ∃ E ℓ μ1 K r0 μ2 μ3, AxOk E ℓ μ1 K r0 μ2 μ3 ∧ 0.361 ≤ axF E ℓ μ1 K r0 μ2 μ3 d 1 θ := by
  have hb : (1:ℝ) ∈ Icc (1:ℝ) 1 := ⟨le_rfl, le_rfl⟩
  rcases le_total d (1 / 2) with d1 | d1
  · rcases le_total θ (1 / 2) with t1 | t1
    · rcases le_total d (1 / 4) with d2 | d2
      · have ok : AxOk (1 / 2) (6931 / 10000) (3 / 2) (9 / 100) (1 / 10) (11 / 100) (13 / 100) :=
          ⟨by norm_num, tan2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        refine ⟨_, _, _, _, _, _, _, ok, axF_corner ok le_rfl (by norm_num) ⟨hd.1, d2⟩ hb
          ⟨hθ.1, t1⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> (unfold axF; norm_num)
      · have ok : AxOk (1 / 4) (13862 / 10000) (22 / 25) (3 / 25) (9 / 50) (83 / 1000) (3 / 25) :=
          ⟨by norm_num, tan4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        refine ⟨_, _, _, _, _, _, _, ok, axF_corner ok le_rfl (by norm_num) ⟨d2, d1⟩ hb
          ⟨hθ.1, t1⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> (unfold axF; norm_num)
    · rcases le_total d (1 / 4) with d2 | d2
      · have ok : AxOk (1 / 2) (6931 / 10000) (7 / 5) (1 / 10) (21 / 250) (1 / 10) (3 / 25) :=
          ⟨by norm_num, tan2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        refine ⟨_, _, _, _, _, _, _, ok, axF_corner ok (by norm_num) le_rfl ⟨hd.1, d2⟩ hb
          ⟨t1, hθ.2⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> (unfold axF; norm_num)
      · have ok : AxOk (1 / 4) (13862 / 10000) (89 / 100) (3 / 25) (17 / 100) (81 / 1000)
            (11 / 100) :=
          ⟨by norm_num, tan4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num⟩
        refine ⟨_, _, _, _, _, _, _, ok, axF_corner ok (by norm_num) le_rfl ⟨d2, d1⟩ hb
          ⟨t1, hθ.2⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> (unfold axF; norm_num)
  · have ok : AxOk 0 0 3 (3 / 10) (37 / 500) (77 / 1000) (77 / 1000) :=
      ⟨by norm_num, tan0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩
    refine ⟨_, _, _, _, _, _, _, ok, axF_corner ok le_rfl le_rfl ⟨d1, hd.2⟩ hb hθ
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> (unfold axF; norm_num)

/-- The piece `d = 1`. -/
theorem axF_ge_d {b θ : ℝ} (hb : b ∈ Icc (0.64:ℝ) 1) (hθ : θ ∈ Icc (0:ℝ) 1) :
    ∃ E ℓ μ1 K r0 μ2 μ3, AxOk E ℓ μ1 K r0 μ2 μ3 ∧ 0.361 ≤ axF E ℓ μ1 K r0 μ2 μ3 1 b θ := by
  have ok : AxOk 0 0 1 (3 / 5) (29 / 100) (17 / 250) (17 / 250) :=
    ⟨by norm_num, tan0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  refine ⟨_, _, _, _, _, _, _, ok, axF_corner ok le_rfl le_rfl ⟨le_rfl, le_rfl⟩ hb hθ
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> (unfold axF; norm_num)

/-- Near `0` the function `η` is `.36 e`. -/
theorem piece0_le {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ∫ s in (0:ℝ)..x, max (1 - 0.36 * s / r) 0 ≤ r / 0.72 := by
  have h1 := Chk.piece_integral (r := r) (c := 0.36) (e₀ := 0) (e₁ := x) (v₀ := 0) hr (by norm_num)
  simp only [zero_add, sub_zero] at h1
  rw [h1]
  have h2 : min (0 - r) 0 = -r := by rw [zero_sub]; exact min_eq_left (by linarith)
  have h3 : 0 ≤ (min (0.36 * x - r) 0) ^ 2 := sq_nonneg _
  simp only [zero_sub, mul_zero] at h2 ⊢
  first
    | rw [h2]
    | skip
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem Nfun_le_left {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hx1 : x ≤ 0.01) :
    Nfun r x ≤ r / 0.72 := by
  refine le_trans (le_of_eq ?_) (piece0_le hr hx)
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hx] at hs
  have : rlow s = 0.36 * s := by
    unfold rlow
    rw [min_eq_left (by linarith [hs.2]), eta_of_le (by linarith [hs.2])]
  rw [this]

theorem Nfun_one_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 0.085) : Nfun r 1 ≤ r / 0.36 := by
  have c1 : Continuous fun s : ℝ ↦ max (1 - 0.36 * s / r) 0 := by fun_prop
  have c2 : Continuous fun s : ℝ ↦ max (1 - 0.36 * (1 - s) / r) 0 := by fun_prop
  have h1 : Nfun r 1 ≤ ∫ s in (0:ℝ)..1, (max (1 - 0.36 * s / r) 0
      + max (1 - 0.36 * (1 - s) / r) 0) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Nfun_integrand_cont r).continuousOn.intervalIntegrable
      (c1.add c2).continuousOn.intervalIntegrable fun s hs ↦ ?_
    have hm : ∀ z : ℝ, 0 ≤ z → max (1 - eta z / r) 0 ≤ max (1 - 0.36 * z / r) 0 := by
      intro z hz
      rcases le_or_gt z 0.2 with k | k
      · refine max_le_max ?_ le_rfl
        have := div_le_div_of_nonneg_right (le_eta hz k) hr.le
        linarith
      · refine max_le ?_ (le_max_right _ _)
        have h2 : eta z = 0.085 := le_antisymm (eta_le z) (by
          have := eta_mono k.le
          have h3 : eta 0.2 = 0.085 := by unfold eta; norm_num
          linarith)
        have : 1 ≤ eta z / r := by rw [h2, le_div_iff₀ hr]; linarith
        exact (by linarith : 1 - eta z / r ≤ 0).trans (le_max_right _ _)
    unfold rlow
    rcases le_total s (1 - s) with k | k
    · rw [min_eq_left k]
      exact (hm s hs.1).trans (le_add_of_nonneg_right (le_max_right _ _))
    · rw [min_eq_right k]
      exact (hm (1 - s) (by linarith [hs.2])).trans (le_add_of_nonneg_left (le_max_right _ _))
  rw [intervalIntegral.integral_add c1.continuousOn.intervalIntegrable
    c2.continuousOn.intervalIntegrable] at h1
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun s : ℝ ↦ max (1 - 0.36 * s / r) 0) 1
  simp only [sub_self, sub_zero] at h2
  rw [h2] at h1
  have h3 := piece0_le hr zero_le_one
  have h4 : r / 0.36 = r / 0.72 + r / 0.72 := by ring
  linarith

end TriangleGame.GroupModel
