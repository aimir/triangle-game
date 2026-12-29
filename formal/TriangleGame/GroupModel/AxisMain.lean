module

public import TriangleGame.GroupModel.AxisNum

/-!
# Near the axes: the lemma

`Core.axis_sum` adds up the estimates for the single vertices, `Core.axis_F` puts in the bound for
`⟨D_b, H_a⟩`, and `Core.axis` is Lemma "axis" of the paper.
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Core

variable {m : ι → ℝ} {T : ℝ} {plan : ℝ → ι × ι} {D H : ℝ → ι → ι → ℝ}

/-- The bound for `⟨D_b, H_a⟩`, with the waste of the row `a`. -/
theorem open_dot_le (h : Core m T plan D H) (hH : Hyp m T D H) (a b : ι) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dot m (D t b) (H t a) ≤ 1 / (2 * r) * ∑ j, m j * H t a j + Nfun r (level m (D t) b) := by
  obtain ⟨E, hE⟩ := h.dense_aux hH b hr
  obtain ⟨h1, h2⟩ := hE t ht
  have h3 : dot m (D t b) (H t a) ≤ ∑ j, (1 / (2 * r) * (m j * H t a j) + m j * E j t) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h4 := h.H_nonneg ht a j
    have h5 := h.H_le_one ht a j
    have h6 : D t b j * H t a j ≤ 1 / (2 * r) * H t a j + E j t := by
      have := mul_le_mul_of_nonneg_right (h1 j).2 h4
      nlinarith [(h1 j).1]
    have := mul_le_mul_of_nonneg_left h6 (h.m_pos j).le
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  linarith

/-- The sum over all vertices. `I` is half of the waste of the row `a`. -/
theorem axis_sum (h : Core m T plan D H) (hH : Hyp m T D H) (a b : ι) {E ℓ μ1 μ2 μ3 r κ ν : ℝ}
    (hr : 0 < r) (hκ0 : 0 < κ) (hκ : κ ≤ r * (1 - Real.exp (-(1 / r)))) (hν0 : 0 ≤ ν)
    (hν : Nfun r 1 ≤ ν) (hE0 : 0 ≤ E)
    (hE : ∀ u, 1 - Real.exp (-u) ≤ 1 - E * (1 + ℓ) + E * u)
    (hμ1 : 0 < μ1) (hμ2 : 0 < μ2) (hμ3 : 0 < μ3) {I : ℝ → ℝ}
    (hI : IsAcc m T plan D H (payG m D H a) I) :
    (1 - level m (D T) a) - level m (D T) b ^ 2 / 2 - ((1 - level m (D T) a) ^ 2 - 2 * I T)
      + E * (1 + ℓ - 1 / (2 * μ1)) * (level m (D T) b - dot m (D T b) (H T a))
      - (E * μ1 + μ2) / 2 * (2 * I T / κ) - (E + μ3 / 2) * ν
      - (1 / μ2 + 1 / μ3) / 2 * ((1 - level m (D T) a) ^ 2 - 2 * I T + level m (D T) b ^ 2)
      ≤ 1 - S m (D T) (H T) a b := by
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  have hL : (0:ℝ) ≤ 1 / (2 * r) := by positivity
  set f := H T a with hf
  have hf0 : ∀ l, 0 ≤ f l := h.H_nonneg hT a
  have hf1 : ∀ l, f l ≤ 1 := h.H_le_one hT a
  obtain ⟨Ib, hIb⟩ := h.exists_pay b
  have acc : ∀ x j, (∃ c, IsAcc m T plan D H (cG m D H x j) c) ∧
      ∃ s, IsAcc m T plan D H (rG m D H x j) s := fun x j ↦ by
    have c1 := fun k l ↦ h.D_cont k l
    have c2 := fun k l ↦ h.H_cont k l
    refine ⟨h.exists_isAcc _ fun p ↦ ?_, h.exists_isAcc _ fun p ↦ ?_⟩
    · exact (h.part_cont p x fun l ↦ by have := c1 l j; fun_prop).mul (c2 x j)
    · have := h.S_cont x j
      unfold rG
      fun_prop
  choose ca hca using fun j ↦ (acc a j).1
  choose ra hra using fun j ↦ (acc a j).2
  choose cb hcb using fun j ↦ (acc b j).1
  choose rb hrb using fun j ↦ (acc b j).2
  choose uT huT using fun j ↦ h.exists_uT a (1 / (2 * r)) j
  choose uN huN using fun j ↦ h.exists_uN a (1 / (2 * r)) j
  choose v hv using fun j ↦ (h.exists_vw f b j).1
  choose w hw using fun j ↦ (h.exists_vw f b j).2
  have key : ∀ j, m j * ((rb j T + cb j T) - 2 * (1 - ra j T - ca j T)
      - (1 - E * (1 + ℓ) + E / (2 * μ1)) * ((1 - f j) * rb j T + cb j T - w j T)
      - (E * μ1 + μ2) / 2 * uT j T ^ 2 - (E + μ3 / 2) * uN j T
      - (1 / μ2 + 1 / μ3) * (v j T - w j T)) ≤ m j * (2 * (D T a j * (1 - H T b j))) := by
    intro j
    refine mul_le_mul_of_nonneg_left ?_ (h.m_pos j).le
    obtain ⟨w0, w1, w2⟩ := h.weighted_point hH hf0 hf1 j (hcb j) (hrb j) (hv j) (hw j) hT
    have a1 := h.static_H a j (hca j) (hra j) hT
    have a2 := h.static_H b j (hcb j) (hrb j) hT
    have a3 := h.r_nonneg hH b j (hrb j) hT
    have a4 := h.H_nonneg hT b j
    exact axis_point (h.r_le a j (hra j) hT) (h.D_nonneg hT a j) rfl (f := f j) (rb := rb j T)
      (by rw [hf]; linarith) (hf0 j) (h.r_nonneg hH a j (hra j) hT) (by ring)
      (by linarith) a4
      (by have := mul_nonneg (sub_nonneg.2 (hf1 j)) a3; linarith) a3 (by linarith) w0
      (h.uT_nonneg hL (huT j) hT) (h.uN_nonneg (huN j) hT)
      (h.c_le_exp a j (hca j) (huT j) (huN j) hT) hE0 hE hμ1 hμ2 hμ3 w2
  have sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ key j
  -- the single sums
  have s1 := h.closed_sum b hIb hcb hrb hT
  have s1' := h.pay_nonneg hIb hT
  have s2 := h.closed_sum a hI hca hra hT
  have s3 := h.sum_nN hf1 hcb hrb hw hT
  have s4 := h.sum_vw hf0 hf1 hrb hv hw hT
  have s5 := h.pay_ge hr hκ0.le hκ rfl hI huT hT
  have s6 := h.uN_sum_le hH hr hν huN hT
  have s7 : ∑ j, m j * (f j * rb j T) ≤ ∑ j, m j * f j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hf0 j) (by
      obtain ⟨w0, w1, -⟩ := h.weighted_point hH hf0 hf1 j (hcb j) (hrb j) (hv j) (hw j) hT
      have a2 := h.static_H b j (hcb j) (hrb j) hT
      have a4 := h.H_nonneg hT b j
      linarith)) (h.m_pos j).le
  have s8 := h.row_ineq hI hT
  have s9 := h.m_sum
  have x1 := (h.level_lt_one a hT).le
  -- the sum of the left sides
  have e1 : ∑ j, m j * ((rb j T + cb j T) - 2 * (1 - ra j T - ca j T)
      - (1 - E * (1 + ℓ) + E / (2 * μ1)) * ((1 - f j) * rb j T + cb j T - w j T)
      - (E * μ1 + μ2) / 2 * uT j T ^ 2 - (E + μ3 / 2) * uN j T
      - (1 / μ2 + 1 / μ3) * (v j T - w j T))
      = ∑ j, m j * (rb j T + cb j T) - 2 * (∑ j, m j - ∑ j, m j * (ra j T + ca j T))
        - (1 - E * (1 + ℓ) + E / (2 * μ1)) * ∑ j, m j * ((1 - f j) * rb j T + cb j T - w j T)
        - (E * μ1 + μ2) / 2 * ∑ j, m j * uT j T ^ 2 - (E + μ3 / 2) * ∑ j, m j * uN j T
        - (1 / μ2 + 1 / μ3) * ∑ j, m j * (v j T - w j T) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have e2 : ∑ j, m j * (2 * (D T a j * (1 - H T b j)))
      = 2 * (level m (D T) a - dot m (D T a) (H T b)) := by
    simp only [level, dot, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have e3 : ∑ j, m j * (D T b j * (1 - f j)) = level m (D T) b - dot m (D T b) f := by
    simp only [level, dot, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e1, e2] at sum
  rw [e3] at s3
  rw [S_eq]
  have c1 : 0 ≤ 1 - E * (1 + ℓ) + E / (2 * μ1) := by
    have k1 := hE 0
    have k2 : 0 ≤ E / (2 * μ1) := by positivity
    simp only [neg_zero, Real.exp_zero, mul_zero] at k1
    linarith
  have m3 := mul_le_mul_of_nonneg_left s3 c1
  have m4 := mul_le_mul_of_nonneg_left (s4.trans (add_le_add_left (s7.trans
    (by linarith : _ ≤ (1 - level m (D T) a) ^ 2 - 2 * I T)) _))
    (by positivity : 0 ≤ 1 / μ2 + 1 / μ3)
  have s5' : ∑ j, m j * uT j T ^ 2 ≤ 2 * (2 * I T / κ) := by
    have : 2 * (2 * I T / κ) = (4 / κ) * I T := by ring
    rw [this]
    have k := mul_le_mul_of_nonneg_left s5 (by positivity : 0 ≤ 4 / κ)
    have k2 : 4 / κ * (κ / 4 * ∑ j, m j * uT j T ^ 2) = ∑ j, m j * uT j T ^ 2 := by field_simp
    linarith
  have m5 := mul_le_mul_of_nonneg_left s5' (by positivity : 0 ≤ (E * μ1 + μ2) / 2)
  have s6' : ∑ j, m j * uN j T ≤ 2 * ν := by
    have := mul_le_mul_of_nonneg_left x1 (by linarith : 0 ≤ 2 * ν)
    linarith
  have m6 := mul_le_mul_of_nonneg_left s6' (by positivity : 0 ≤ E + μ3 / 2)
  have e4 : E * (1 + ℓ - 1 / (2 * μ1)) = 1 - (1 - E * (1 + ℓ) + E / (2 * μ1)) := by ring
  rw [e4]
  generalize 1 - E * (1 + ℓ) + E / (2 * μ1) = C at *
  generalize 2 * I T / κ = J at *
  generalize dot m (D T b) f = sb at *
  generalize dot m (D T a) (H T b) = sa at *
  generalize (∑ j, m j * (rb j T + cb j T)) = q1 at *
  generalize (∑ j, m j * (ra j T + ca j T)) = q2 at *
  generalize (∑ j, m j * ((1 - f j) * rb j T + cb j T - w j T)) = q3 at *
  generalize (∑ j, m j * (v j T - w j T)) = q4 at *
  generalize (∑ j, m j * uT j T ^ 2) = q5 at *
  generalize (∑ j, m j * uN j T) = q6 at *
  linarith

/-- The bound `axF`. The share `θ` of the waste does not depend on the multipliers. -/
theorem axis_F (h : Core m T plan D H) (hH : Hyp m T D H) (a b : ι) {e d y : ℝ} (he : 0 < e)
    (he1 : e ≤ 1 / 256) (hd : 0 < d) (hd1 : 1 - level m (D T) a = d * e)
    (hy : level m (D T) b = y * e) (hy1 : y ≤ 1) :
    ∃ θ ∈ Icc (0:ℝ) 1, ∀ E ℓ μ1 K r0 μ2 μ3, AxOk E ℓ μ1 K r0 μ2 μ3 →
      e * axF E ℓ μ1 K r0 μ2 μ3 d y θ ≤ 1 - S m (D T) (H T) a b := by
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  obtain ⟨I, hI⟩ := h.exists_pay a
  have hI0 := h.pay_nonneg hI hT
  have s8 := h.row_ineq hI hT
  have s9 := h.m_sum
  have hf : 0 ≤ ∑ j, m j * H T a j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (h.m_pos j).le (h.H_nonneg hT a j)
  have hde : 0 < (d * e) ^ 2 := by positivity
  have hyb := h.level_nonneg hT b
  rw [hd1] at s8
  have hθ : 2 * I T = 2 * I T / (d * e) ^ 2 * (d * e) ^ 2 := by field_simp
  have hθ0 : 0 ≤ 2 * I T / (d * e) ^ 2 := by positivity
  have hθ1' : 2 * I T / (d * e) ^ 2 ≤ 1 := by rw [div_le_one hde]; linarith
  refine ⟨2 * I T / (d * e) ^ 2, ⟨hθ0, hθ1'⟩, ?_⟩
  rintro E ℓ μ1 K r0 μ2 μ3 ⟨hE, htan, h1, hg, hK, hK1, hr0, h2, h3⟩
  have hr : 0 < K * e := by positivity
  have hr1 : K * e ≤ 0.085 := by nlinarith
  have sum := h.axis_sum hH a b (ν := K * e / 0.36) hr (κ := K * e * (65535 / 65536))
    (by positivity) (Chk.kappa_le hr hr1) (by positivity) (Nfun_one_le hr hr1) hE htan h1 h2 h3 hI
  have hsb := h.open_dot_le hH a b (r := r0 * e) (by positivity) hT
  have hN := Nfun_le_left (r := r0 * e) (by positivity) hyb (by rw [hy]; nlinarith)
  rw [hd1] at sum
  have hθ1 : 0 ≤ 1 - 2 * I T / (d * e) ^ 2 := by linarith
  generalize 2 * I T / (d * e) ^ 2 = θ at *
  rw [hθ] at sum s8
  have hsb' : dot m (D T b) (H T a) ≤ e * (d ^ 2 * (1 - θ) / (2 * r0) + r0 / 0.72) := by
    have k1 : 1 / (2 * (r0 * e)) * ∑ j, m j * H T a j
        ≤ 1 / (2 * (r0 * e)) * ((d * e) ^ 2 * (1 - θ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have k2 : 1 / (2 * (r0 * e)) * ((d * e) ^ 2 * (1 - θ)) + r0 * e / 0.72
        = e * (d ^ 2 * (1 - θ) / (2 * r0) + r0 / 0.72) := by field_simp
    linarith
  rw [hy] at sum
  have hg0 : 0 ≤ E * (1 + ℓ - 1 / (2 * μ1)) := mul_nonneg hE (by linarith)
  have m1 := mul_le_mul_of_nonneg_left hsb' hg0
  have e1 : θ * (d * e) ^ 2 / (K * e * (65535 / 65536))
      = e * (θ * d ^ 2 / (K * (65535 / 65536))) := by field_simp
  have e2 : K * e / 0.36 = e * (K / 0.36) := by ring
  rw [e1, e2] at sum
  -- the terms with an extra factor `e`
  have p1 : e * (e * (y ^ 2 / 2 + d ^ 2 * (1 - θ)))
      ≤ e * (1 / 256 * (y ^ 2 / 2 + d ^ 2 * (1 - θ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 (by positivity)) he.le
  have p2 : e * (e * ((1 / μ2 + 1 / μ3) / 2 * (d ^ 2 + y ^ 2)))
      ≤ e * (1 / 256 * ((1 / μ2 + 1 / μ3) / 2 * (d ^ 2 + y ^ 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 (by positivity)) he.le
  have p3 : 0 ≤ (1 / μ2 + 1 / μ3) / 2 * (θ * (d * e) ^ 2) := by positivity
  refine le_trans ?_ sum
  unfold axF
  generalize E * (1 + ℓ - 1 / (2 * μ1)) = g at *
  generalize (1 / μ2 + 1 / μ3) / 2 = G at *
  generalize d ^ 2 * (1 - θ) / (2 * r0) = u1 at *
  generalize θ * d ^ 2 / (K * (65535 / 65536)) = u2 at *
  generalize dot m (D T b) (H T a) = sb at *
  linarith

/-- Lemma "axis" of the paper. -/
theorem axis (h : Core m T plan D H) (hH : Hyp m T D H) {a b : ι}
    (hab : level m (D T) b ≤ level m (D T) a)
    (he1 : edge (level m (D T) a) (level m (D T) b) ≤ 1 / 256) :
    S m (D T) (H T) a b < 1 - eta (edge (level m (D T) a) (level m (D T) b)) := by
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  have hx := h.level_lt_one a hT
  have hy := h.level_nonneg hT b
  have hedge : edge (level m (D T) a) (level m (D T) b)
      = max (level m (D T) b) (1 - level m (D T) a) := by
    rw [edge, min_eq_right hab, max_eq_left hab]
  rw [hedge] at he1 ⊢
  rw [eta_of_le (he1.trans (by norm_num))]
  rcases le_total (1 - level m (D T) a) (level m (D T) b) with k | k
  · -- `e = x_b`
    rw [max_eq_left k] at he1 ⊢
    have he : 0 < level m (D T) b := by linarith
    have hd : 0 < (1 - level m (D T) a) / level m (D T) b := div_pos (by linarith) he
    have hd1 : (1 - level m (D T) a) / level m (D T) b ≤ 1 := (div_le_one he).2 k
    obtain ⟨θ, hθ, hF⟩ := h.axis_F hH a b he he1 hd (by field_simp) (one_mul _).symm le_rfl
    obtain ⟨E, ℓ, μ1, K, r0, μ2, μ3, ok, hge⟩ := axF_ge_b ⟨hd.le, hd1⟩ hθ
    have := (mul_le_mul_of_nonneg_left hge he.le).trans (hF _ _ _ _ _ _ _ ok)
    linarith
  · -- `e = 1 - x_a`
    rw [max_eq_right k] at he1 ⊢
    have he : 0 < 1 - level m (D T) a := by linarith
    rcases lt_or_ge (level m (D T) b) (0.64 * (1 - level m (D T) a)) with k1 | k1
    · have h1 := h.A_le hT a b
      have h2 := h.A_le hT b a
      rw [S_eq]
      linarith
    · have hb1 : level m (D T) b / (1 - level m (D T) a) ≤ 1 := (div_le_one he).2 k
      have hb0 : 0.64 ≤ level m (D T) b / (1 - level m (D T) a) := by
        rw [le_div_iff₀ he]; exact k1
      obtain ⟨θ, hθ, hF⟩ := h.axis_F hH a b he he1 one_pos (one_mul _).symm
        (by field_simp) hb1
      obtain ⟨E, ℓ, μ1, K, r0, μ2, μ3, ok, hge⟩ := axF_ge_d ⟨hb0, hb1⟩ hθ
      have := (mul_le_mul_of_nonneg_left hge he.le).trans (hF _ _ _ _ _ _ _ ok)
      linarith

end Core

end TriangleGame.GroupModel
