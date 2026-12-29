module

public import TriangleGame.GroupModel.Basic
public import TriangleGame.GroupModel.Eta

/-!
# One row of the group model

The inequalities of the sections "One row" and "What the hypothesis gives" of the paper, as statements
about functions of the time.
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Φ` is the integral over the time of `G (present play) t`. -/
def IsAcc (m : ι → ℝ) (T : ℝ) (plan : ℝ → ι × ι) (D H : ℝ → ι → ι → ℝ) (G : ι × ι → ℝ → ℝ)
    (Φ : ℝ → ℝ) : Prop :=
  Φ 0 = 0 ∧ ContinuousOn Φ (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T, Good m plan D H t → HasDerivAt Φ (G (plan t) t) t

/-- The integrand of `∫ d_a`. -/
def payG (m : ι → ℝ) (D H : ℝ → ι → ι → ℝ) (a : ι) (p : ι × ι) (t : ℝ) : ℝ :=
  part m p a fun l ↦ level m (D t) a - dot m (D t a) (H t l)

/-- The hypothesis (H) of the paper. -/
def Hyp (m : ι → ℝ) (T : ℝ) (D H : ℝ → ι → ι → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ k l, eta (edge (level m (D t) k) (level m (D t) l)) ≤ 1 - S m (D t) (H t) k l

theorem part_add (m : ι → ℝ) (p : ι × ι) (a : ι) (F G : ι → ℝ) :
    part m p a (fun l ↦ F l + G l) = part m p a F + part m p a G := by
  simp only [part, ← Finset.sum_add_distrib, mul_add]

theorem part_const_mul (m : ι → ℝ) (p : ι × ι) (a : ι) (c : ℝ) (F : ι → ℝ) :
    part m p a (fun l ↦ c * F l) = c * part m p a F := by
  simp only [part, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem part_const (m : ι → ℝ) (p : ι × ι) (a : ι) (c : ℝ) :
    part m p a (fun _ ↦ c) = c * lspeed m p a := by
  simp only [part, lspeed, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exchange of the sum over the vertices `j` and the sum over the partners `l`. -/
theorem sum_part (m : ι → ℝ) (p : ι × ι) (a : ι) (F : ι → ι → ℝ) (w : ι → ℝ) :
    ∑ j, m j * (part m p a (fun l ↦ F l j) * w j) = part m p a fun l ↦ dot m (F l) w := by
  simp only [part, dot, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem sum_speed (m : ι → ℝ) (p : ι × ι) (a : ι) (w : ι → ℝ) :
    ∑ j, m j * (speed p a j * w j) = part m p a w := rfl

namespace Core

variable {m : ι → ℝ} {T : ℝ} {plan : ℝ → ι × ι} {D H : ℝ → ι → ι → ℝ}

theorem part_cont (_h : Core m T plan D H) (p : ι × ι) (a : ι) {F : ι → ℝ → ℝ}
    (hF : ∀ l, ContinuousOn (F l) (Icc 0 T)) :
    ContinuousOn (fun t ↦ part m p a fun l ↦ F l t) (Icc 0 T) :=
  continuousOn_finsetSum _ fun l _ ↦ continuousOn_const.mul (continuousOn_const.mul (hF l))

theorem exists_isAcc (h : Core m T plan D H) (G : ι × ι → ℝ → ℝ)
    (hG : ∀ p, ContinuousOn (G p) (Icc 0 T)) : ∃ Φ, IsAcc m T plan D H G Φ :=
  h.acc G hG

theorem dot_nonneg (h : Core m T plan D H) {u v : ι → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) :
    0 ≤ dot m u v :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (h.m_pos k).le (mul_nonneg (hu k) (hv k))

theorem dot_mono (h : Core m T plan D H) {u v u' v' : ι → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hv : ∀ k, 0 ≤ v k) (huu : ∀ k, u k ≤ u' k) (hvv : ∀ k, v k ≤ v' k) :
    dot m u v ≤ dot m u' v' :=
  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (mul_le_mul (huu k) (hvv k) (hv k) ((hu k).trans (huu k))) (h.m_pos k).le

/-- `A = ⟨D_a, H_l⟩ ≤ x_a`. -/
theorem A_le (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (a l : ι) :
    dot m (D t a) (H t l) ≤ level m (D t) a := by
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (h.m_pos k).le
  exact mul_le_of_le_one_right (h.D_nonneg ht _ _) (h.H_le_one ht _ _)

theorem A_nonneg (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (a l : ι) :
    0 ≤ dot m (D t a) (H t l) :=
  h.dot_nonneg (h.D_nonneg ht a) (h.H_nonneg ht l)

theorem payG_nonneg (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (a : ι) (p : ι × ι) :
    0 ≤ payG m D H a p t :=
  h.part_nonneg p a fun l _ ↦ sub_nonneg.2 (h.A_le ht a l)

theorem payG_cont (h : Core m T plan D H) (a : ι) (p : ι × ι) :
    ContinuousOn (payG m D H a p) (Icc 0 T) :=
  h.part_cont p a fun l ↦ (h.level_cont a).sub (h.dot_cont (h.D_cont a) (h.H_cont l))

/-- The integral `∫ d_a`, up to the time `t`. -/
theorem exists_pay (h : Core m T plan D H) (a : ι) :
    ∃ I, IsAcc m T plan D H (payG m D H a) I :=
  h.exists_isAcc _ (h.payG_cont a)

theorem pay_nonneg (h : Core m T plan D H) {a : ι} {I : ℝ → ℝ}
    (hI : IsAcc m T plan D H (payG m D H a) I) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ I t := by
  have := h.mono le_rfl ht.1 ht.2 hI.2.1 fun u _ hu g ↦
    ⟨_, hI.2.2 u hu g, h.payG_nonneg ⟨hu.1.le, hu.2.le⟩ a _⟩
  rwa [hI.1] at this

/-- The hits of the row `a` on the vertex `j`: part of the derivative of `D²`. -/
theorem hit_le_sqSpeed (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (p : ι × ι) (a j : ι) :
    part m p a (fun l ↦ D t l j) ≤ sqSpeed m (D t) p a j := by
  refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (h.m_pos l).le
  beta_reduce
  rw [h.D_symm ht l j]
  exact le_add_of_nonneg_right (mul_nonneg (h.D_nonneg ht _ _) (speed_nonneg _ _ _))

theorem hit_nonneg (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (p : ι × ι) (a j : ι) :
    0 ≤ part m p a (fun l ↦ D t l j) :=
  h.part_nonneg p a fun l _ ↦ h.D_nonneg ht l j

/-- Upper bound for the derivative of `H_{aj}`: own hits and free claims. -/
theorem H_deriv_le (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (p : ι × ι) (a j : ι) :
    -2 * sqSpeed m (D t) p a j * H t a j
        - speed p a j * (2 * max (1 - S m (D t) (H t) a j) 0)
      ≤ -(2 * part m p a (fun l ↦ D t l j) * H t a j)
        - speed p a j * (2 * max (1 - S m (D t) (H t) a j) 0) := by
  have := mul_le_mul_of_nonneg_right (h.hit_le_sqSpeed ht p a j) (h.H_nonneg ht a j)
  linarith

/-- The balance of one row. -/
theorem row_ineq (h : Core m T plan D H) {a : ι} {I : ℝ → ℝ}
    (hI : IsAcc m T plan D H (payG m D H a) I) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j, m j * H t a j + 2 * I t ≤ (1 - level m (D t) a) ^ 2 - (1 - ∑ j, m j) := by
  have := h.mono (F := fun t ↦ (1 - level m (D t) a) ^ 2 - ∑ j, m j * H t a j - 2 * I t) le_rfl
    ht.1 ht.2 ?_ fun u _ hu g ↦ ?_
  · have h0 : ∑ j, m j * H 0 a j = ∑ j, m j := by simp [h.H_zero]
    simp only [h.level_zero, h0, hI.1] at this
    linarith
  · refine (((continuousOn_const.sub (h.level_cont a)).pow 2).sub ?_).sub
      (continuousOn_const.mul hI.2.1)
    exact continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (h.H_cont a j)
  · have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
    refine ⟨_, ((((h.level_deriv g a).const_sub 1).fun_pow 2).fun_sub
      (HasDerivAt.fun_sum fun j _ ↦ (g.2.2.2 a j).const_mul (m j))).fun_sub
      ((hI.2.2 u hu g).const_mul 2), ?_⟩
    set p := plan u
    set x := level m (D u) a
    have h1 : ∑ j, m j * (-2 * sqSpeed m (D u) p a j * H u a j
        - speed p a j * (2 * max (1 - S m (D u) (H u) a j) 0))
        ≤ ∑ j, m j * (-(2 * part m p a (fun l ↦ D u l j) * H u a j)
        - speed p a j * (2 * max (1 - S m (D u) (H u) a j) 0)) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h.H_deriv_le hu' p a j) (h.m_pos j).le
    have h2 : ∑ j, m j * (-(2 * part m p a (fun l ↦ D u l j) * H u a j)
        - speed p a j * (2 * max (1 - S m (D u) (H u) a j) 0))
        = -2 * part m p a (fun l ↦ dot m (D u l) (H u a) + max (1 - S m (D u) (H u) a l) 0) := by
      rw [part_add, ← sum_part, mul_add, part, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : part m p a (fun l ↦ 1 - dot m (D u a) (H u l))
        ≤ part m p a (fun l ↦ dot m (D u l) (H u a) + max (1 - S m (D u) (H u) a l) 0) := by
      refine h.part_mono p a fun l _ ↦ ?_
      have := le_max_left (1 - S m (D u) (H u) a l) 0
      rw [S_eq] at this ⊢
      linarith
    have h4 : part m p a (fun l ↦ 1 - dot m (D u a) (H u l)) =
        (1 - x) * lspeed m p a + payG m D H a p u := by
      rw [payG, ← part_const, ← part_add]
      congr 1
      ext l
      ring
    rw [h4] at h3
    rw [h2] at h1
    push_cast
    simp only [pow_one]
    linarith

/-- `(1 - x_a)² ≥ ζ²`, with the sum of the open part. -/
theorem open_le (h : Core m T plan D H) (a : ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j, m j * H t a j ≤ (1 - level m (D t) a) ^ 2 - (1 - ∑ j, m j) := by
  obtain ⟨I, hI⟩ := h.exists_pay a
  have := h.row_ineq hI ht
  have := h.pay_nonneg hI ht
  linarith

theorem level_lt_one (h : Core m T plan D H) (a : ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    level m (D t) a < 1 := by
  by_contra hc
  have hc := not_lt.1 hc
  have hcont : ContinuousOn (fun t ↦ level m (D t) a) (Icc 0 t) :=
    (h.level_cont a).mono (Icc_subset_Icc_right ht.2)
  obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc ht.1 hcont
    (show (1:ℝ) ∈ Icc _ _ from ⟨by rw [h.level_zero]; norm_num, hc⟩)
  have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have h1 := h.open_le a hs'
  have h2 : 0 ≤ ∑ j, m j * H s a j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (h.m_pos j).le (h.H_nonneg hs' a j)
  have h3 := h.m_sum
  simp only at hs1
  rw [hs1] at h1
  norm_num at h1
  linarith

/-- `x_a ≤ 1 - ζ`. -/
theorem level_le (h : Core m T plan D H) (a : ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(1 - ∑ j, m j) ≤ 1 - level m (D t) a := by
  have h1 := h.open_le a ht
  have h2 : 0 ≤ ∑ j, m j * H t a j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (h.m_pos j).le (h.H_nonneg ht a j)
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.level_lt_one a ht], by linarith⟩

/-! ### Consequences of (H) -/

theorem rho_ge (_h : Core m T plan D H) (hH : Hyp m T D H) {t : ℝ} (ht : t ∈ Icc 0 T) (a l : ι) :
    rlow (level m (D t) a) ≤ 1 - S m (D t) (H t) a l :=
  (rlow_le_eta_edge _ _).trans (hH t ht a l)

theorem rlow_level_nonneg (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (a : ι) :
    0 ≤ rlow (level m (D t) a) :=
  rlow_nonneg (h.level_nonneg ht a) (h.level_lt_one a ht).le

/-- The excess of `D_{kj}` over `1/(2r)`: pointwise bound by functions `E j` whose average is at most
`Nfun r x_k`. -/
theorem dense_aux (h : Core m T plan D H) (hH : Hyp m T D H) (k : ι) {r : ℝ} (hr : 0 < r) :
    ∃ E : ι → ℝ → ℝ, ∀ t ∈ Icc 0 T, (∀ j, 0 ≤ E j t ∧ D t k j ≤ 1 / (2 * r) + E j t) ∧
      ∑ j, m j * E j t ≤ Nfun r (level m (D t) k) := by
  have hG : ∀ j, ∃ E, IsAcc m T plan D H
      (fun p t ↦ speed p k j * max (1 - rlow (level m (D t) k) / r) 0) E := fun j ↦
    h.exists_isAcc _ fun p ↦ by
      have c1 := h.level_cont k
      have c2 : ContinuousOn (fun t ↦ rlow (level m (D t) k)) (Icc 0 T) :=
        rlow_continuous.comp_continuousOn c1
      fun_prop
  choose E hE using hG
  refine ⟨E, fun t ht ↦ ⟨fun j ↦ ⟨?_, ?_⟩, ?_⟩⟩
  · have := h.mono le_rfl ht.1 ht.2 (hE j).2.1 fun u _ hu g ↦ ⟨_, (hE j).2.2 u hu g,
      mul_nonneg (speed_nonneg _ _ _) (le_max_right _ _)⟩
    rwa [(hE j).1] at this
  · have := h.mono (F := fun t ↦ E j t - D t k j - 1 / (2 * r) * H t k j) le_rfl ht.1 ht.2
      (((hE j).2.1.sub (h.D_cont k j)).sub (continuousOn_const.mul (h.H_cont k j)))
      fun u _ hu g ↦ ⟨_, (((hE j).2.2 u hu g).fun_sub (g.2.2.1 k j)).fun_sub
        ((g.2.2.2 k j).const_mul (1 / (2 * r))), by
        have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
        have h1 := h.rho_ge hH hu' k j
        have h2 := mul_nonneg (h.sqSpeed_nonneg hu' (plan u) k j) (h.H_nonneg hu' k j)
        have h3 := le_max_left (1 - rlow (level m (D u) k) / r) 0
        have h4 := le_max_left (1 - S m (D u) (H u) k j) 0
        have h5 := speed_nonneg (plan u) k j
        beta_reduce
        generalize speed (plan u) k j = v at *
        generalize max (1 - S m (D u) (H u) k j) 0 = R at *
        generalize max (1 - rlow (level m (D u) k) / r) 0 = M at *
        have h6 : 1 - R / r ≤ M := by
          refine le_trans ?_ h3
          have : rlow (level m (D u) k) / r ≤ R / r := by gcongr; linarith
          linarith
        have h7 := mul_le_mul_of_nonneg_left h6 h5
        have h8 : 0 ≤ 1 / (2 * r) * (2 * (sqSpeed m (D u) (plan u) k j * H u k j)) := by positivity
        have h9 : 1 / (2 * r) * (v * (2 * R)) = v * (R / r) := by field_simp
        nlinarith⟩
    simp only [(hE j).1, h.D_zero, h.H_zero] at this
    have h1 : 0 ≤ 1 / (2 * r) * H t k j := mul_nonneg (by positivity) (h.H_nonneg ht k j)
    linarith
  · have := h.mono (F := fun t ↦ Nfun r (level m (D t) k) - ∑ j, m j * E j t) le_rfl ht.1 ht.2
      (((Nfun_continuous r).comp_continuousOn (h.level_cont k)).sub
        (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hE j).2.1))
      fun u _ hu g ↦ ⟨_, ((Nfun_deriv r _).comp u (h.level_deriv g k)).fun_sub
        (HasDerivAt.fun_sum fun j _ ↦ ((hE j).2.2 u hu g).const_mul (m j)), by
        rw [← part, part_const]; simp⟩
    simp only [(hE _).1, h.level_zero, Nfun_zero] at this
    simp only [mul_zero, Finset.sum_const_zero, sub_zero] at this
    linarith

theorem dense (h : Core m T plan D H) (hH : Hyp m T D H) (k : ι) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j, m j * max (D t k j - 1 / (2 * r)) 0 ≤ Nfun r (level m (D t) k) := by
  obtain ⟨E, hE⟩ := h.dense_aux hH k hr
  refine le_trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (h.m_pos j).le)
    (hE t ht).2
  have := (hE t ht).1 j
  exact max_le (by linarith) this.1

/-- Lemma "both" of the paper, in the form with a free parameter `r`. -/
theorem both (h : Core m T plan D H) (hH : Hyp m T D H) (a b : ι) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dot m (D t b) (H t a) ≤ (1 - level m (D t) a) ^ 2 / (2 * r) + Nfun r (level m (D t) b) := by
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
  have h4 := h.open_le a ht
  have h5 := h.m_sum
  have h6 : 1 / (2 * r) * ∑ j, m j * H t a j ≤ 1 / (2 * r) * (1 - level m (D t) a) ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h7 : 1 / (2 * r) * (1 - level m (D t) a) ^ 2 = (1 - level m (D t) a) ^ 2 / (2 * r) := by
    ring
  linarith

end Core

end TriangleGame.GroupModel
