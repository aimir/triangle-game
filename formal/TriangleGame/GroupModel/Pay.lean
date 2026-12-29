module

public import TriangleGame.GroupModel.Rows
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The "pay" inequality and the coupling of two rows
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `1 - exp (-θ) ≥ κ θ` on `[0, 1/r]` for `κ = r (1 - exp (-1/r))`. -/
theorem one_sub_exp_ge {r κ θ : ℝ} (hr : 0 < r) (hκ : κ ≤ r * (1 - Real.exp (-(1 / r))))
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / r) : κ * θ ≤ 1 - Real.exp (-θ) := by
  have h2 : r * θ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 hr.le
    rwa [mul_one_div_cancel hr.ne'] at this
  have h3 := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-(1 / r)))
    (sub_nonneg.2 h2) (mul_nonneg hr.le h0) (by ring)
  have h4 : (1 - r * θ) • (0:ℝ) + (r * θ) • (-(1 / r)) = -θ := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [h4] at h3
  simp only [smul_eq_mul, Real.exp_zero] at h3
  have := mul_le_mul_of_nonneg_right hκ h0
  linarith

/-- The integrand of the bounded part `u^T_j` of the own hits. -/
def uTG (m : ι → ℝ) (D : ℝ → ι → ι → ℝ) (a : ι) (L : ℝ) (j : ι) (p : ι × ι) (t : ℝ) : ℝ :=
  part m p a fun l ↦ 2 * min (D t l j) L

/-- The integrand of the excess part `u^N_j` of the own hits. -/
def uNG (m : ι → ℝ) (D : ℝ → ι → ι → ℝ) (a : ι) (L : ℝ) (j : ι) (p : ι × ι) (t : ℝ) : ℝ :=
  part m p a fun l ↦ 2 * max (D t l j - L) 0

namespace Core

variable {m : ι → ℝ} {T : ℝ} {plan : ℝ → ι × ι} {D H : ℝ → ι → ι → ℝ}

theorem exists_uT (h : Core m T plan D H) (a : ι) (L : ℝ) (j : ι) :
    ∃ u, IsAcc m T plan D H (uTG m D a L j) u :=
  h.exists_isAcc _ fun p ↦ h.part_cont p a fun l ↦ by have := h.D_cont l j; fun_prop

theorem exists_uN (h : Core m T plan D H) (a : ι) (L : ℝ) (j : ι) :
    ∃ u, IsAcc m T plan D H (uNG m D a L j) u :=
  h.exists_isAcc _ fun p ↦ h.part_cont p a fun l ↦ by have := h.D_cont l j; fun_prop

theorem uT_nonneg (h : Core m T plan D H) {a : ι} {L : ℝ} (hL : 0 ≤ L) {j : ι} {u : ℝ → ℝ}
    (hu : IsAcc m T plan D H (uTG m D a L j) u) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ u t := by
  have := h.mono le_rfl ht.1 ht.2 hu.2.1 fun v _ hv g ↦ ⟨_, hu.2.2 v hv g,
    h.part_nonneg _ a fun l _ ↦
      mul_nonneg zero_le_two (le_min (h.D_nonneg ⟨hv.1.le, hv.2.le⟩ l j) hL)⟩
  rwa [hu.1] at this

theorem uN_nonneg (h : Core m T plan D H) {a : ι} {L : ℝ} {j : ι} {u : ℝ → ℝ}
    (hu : IsAcc m T plan D H (uNG m D a L j) u) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ u t := by
  have := h.mono le_rfl ht.1 ht.2 hu.2.1 fun v _ hv g ↦ ⟨_, hu.2.2 v hv g,
    h.part_nonneg _ a fun l _ ↦ mul_nonneg zero_le_two (le_max_right _ _)⟩
  rwa [hu.1] at this

/-- `u^T_j(t) ≤ ∑ m_l D_{al}(t) 2 min (D_{lj}(t), L)`. -/
theorem uT_le (h : Core m T plan D H) {a : ι} {L : ℝ} {j : ι} {u : ℝ → ℝ}
    (hu : IsAcc m T plan D H (uTG m D a L j) u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t ≤ dot m (D t a) fun l ↦ 2 * min (D t l j) L := by
  have := h.mono (F := fun s ↦ ∑ l, m l * (D s a l * (2 * min (D t l j) L)) - u s) le_rfl ht.1 ht.2
    ((continuousOn_finsetSum _ fun l _ ↦
      continuousOn_const.mul ((h.D_cont a l).mul continuousOn_const)).sub hu.2.1)
    fun v hv1 hv g ↦ by
      refine ⟨_, (HasDerivAt.fun_sum fun l _ ↦
        ((g.2.2.1 a l).mul_const (2 * min (D t l j) L)).const_mul (m l)).fun_sub (hu.2.2 v hv g), ?_⟩
      rw [← part]
      refine sub_nonneg.2 (h.part_mono _ a fun l _ ↦ ?_)
      have := h.D_mono hv.1.le hv1.2.le ht.2 l j
      gcongr
  simp only [h.D_zero, hu.1] at this
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, sub_zero] at this
  simp only [dot]
  linarith

/-- The first part of Lemma "pay": `∑ m_j u^N_j ≤ 2 ν x_a`. -/
theorem uN_sum_le (h : Core m T plan D H) (hH : Hyp m T D H) {a : ι} {r ν : ℝ} (hr : 0 < r)
    (hν : Nfun r 1 ≤ ν) {u : ι → ℝ → ℝ}
    (hu : ∀ j, IsAcc m T plan D H (uNG m D a (1 / (2 * r)) j) (u j)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j, m j * u j t ≤ 2 * ν * level m (D t) a := by
  have := h.mono (F := fun s ↦ 2 * ν * level m (D s) a - ∑ j, m j * u j s) le_rfl ht.1 ht.2
    ((continuousOn_const.mul (h.level_cont a)).sub
      (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hu j).2.1)) fun v _ hv g ↦ by
      refine ⟨_, ((h.level_deriv g a).const_mul (2 * ν)).fun_sub
        (HasDerivAt.fun_sum fun j _ ↦ ((hu j).2.2 v hv g).const_mul (m j)), ?_⟩
      have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
      have h1 := sum_part m (plan v) a (fun l j ↦ 2 * max (D v l j - 1 / (2 * r)) 0) fun _ ↦ 1
      simp only [mul_one] at h1
      simp only [uNG]
      rw [h1, ← part_const]
      refine sub_nonneg.2 (h.part_mono _ a fun l _ ↦ ?_)
      have h2 := h.dense hH l hr hv'
      have h3 : Nfun r (level m (D v) l) ≤ Nfun r 1 := Nfun_mono r (h.level_lt_one l hv').le
      have h4 : dot m (fun j ↦ 2 * max (D v l j - 1 / (2 * r)) 0) (fun _ ↦ 1)
          = 2 * ∑ j, m j * max (D v l j - 1 / (2 * r)) 0 := by
        simp only [dot, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h4]
      linarith
  simp only [(hu _).1, h.level_zero] at this
  simp only [mul_zero, Finset.sum_const_zero, sub_zero] at this
  linarith

/-- One partner `l` in the second part of Lemma "pay". -/
theorem pay_point (h : Core m T plan D H) (a l : ι) {r κ L : ℝ} (hr : 0 < r) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ r * (1 - Real.exp (-(1 / r)))) (hL : L = 1 / (2 * r)) {t : ℝ} (ht : t ∈ Icc 0 T)
    {w : ι → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw : ∀ j, w j ≤ dot m (D t a) fun i ↦ 2 * min (D t i j) L) :
    κ / 2 * dot m (fun j ↦ 2 * min (D t l j) L) w ≤ level m (D t) a - dot m (D t a) (H t l) := by
  have hL0 : 0 < L := by rw [hL]; positivity
  have hmin : ∀ k j, 0 ≤ min (D t k j) L := fun k j ↦ le_min (h.D_nonneg ht k j) hL0.le
  have h2 : dot m (fun j ↦ 2 * min (D t l j) L) w ≤ dot m (fun j ↦ 2 * min (D t l j) L)
      (fun j ↦ dot m (D t a) fun i ↦ 2 * min (D t i j) L) :=
    h.dot_mono (fun j ↦ mul_nonneg zero_le_two (hmin l j)) hw0 (fun _ ↦ le_rfl) hw
  have h3 : κ / 2 * dot m (fun j ↦ 2 * min (D t l j) L)
        (fun j ↦ dot m (D t a) fun i ↦ 2 * min (D t i j) L) =
      ∑ i, m i * (D t a i *
        (κ * (2 * dot m (fun j ↦ min (D t l j) L) fun j ↦ min (D t i j) L))) := by
    simp only [dot, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : level m (D t) a - dot m (D t a) (H t l) = ∑ i, m i * (D t a i * (1 - H t l i)) := by
    simp only [level, dot, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h4]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [h3]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (h.D_nonneg ht a i)) (h.m_pos i).le
  have h6 : dot m (fun j ↦ min (D t l j) L) (fun j ↦ min (D t i j) L) ≤ L * level m (D t) l := by
    simp only [dot, level, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have := mul_le_mul (min_le_left (D t l j) L) (min_le_right (D t i j) L) (hmin i j)
      (h.D_nonneg ht l j)
    have := mul_le_mul_of_nonneg_left this (h.m_pos j).le
    linarith
  have h7 := (h.level_lt_one l ht).le
  have h8 : 2 * dot m (fun j ↦ min (D t l j) L) (fun j ↦ min (D t i j) L) ≤ 1 / r := by
    have h9 : 1 / r = 2 * (L * 1) := by rw [hL]; field_simp
    rw [h9]
    have := mul_le_mul_of_nonneg_left h7 hL0.le
    linarith
  refine (one_sub_exp_ge hr hκ (mul_nonneg zero_le_two
    (h.dot_nonneg (hmin l) (hmin i))) h8).trans ?_
  have h9 := h.H_le_exp ht l i
  have h10 : dot m (fun j ↦ min (D t l j) L) (fun j ↦ min (D t i j) L) ≤ dot m (D t l) (D t i) :=
    h.dot_mono (hmin l) (hmin i) (fun j ↦ min_le_left _ _) fun j ↦ min_le_left _ _
  have h11 := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h10 zero_le_two))
  linarith

/-- The second part of Lemma "pay": `∫ d_a ≥ (κ/4) ∑ m_j (u^T_j)²`. -/
theorem pay_ge (h : Core m T plan D H) {a : ι} {r κ L : ℝ} (hr : 0 < r) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ r * (1 - Real.exp (-(1 / r)))) (hL : L = 1 / (2 * r)) {I : ℝ → ℝ}
    (hI : IsAcc m T plan D H (payG m D H a) I)
    {u : ι → ℝ → ℝ} (hu : ∀ j, IsAcc m T plan D H (uTG m D a L j) (u j))
    {t : ℝ} (ht : t ∈ Icc 0 T) : κ / 4 * ∑ j, m j * u j t ^ 2 ≤ I t := by
  have hL0 : 0 < L := by rw [hL]; positivity
  have hc : ContinuousOn (fun s ↦ I s - κ / 4 * ∑ j, m j * u j s ^ 2) (Icc 0 T) := by
    refine hI.2.1.sub (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦ ?_))
    exact continuousOn_const.mul ((hu j).2.1.pow 2)
  have hd : ∀ v ∈ Ioo 0 t, v ∈ Ioo 0 T → Good m plan D H v →
      ∃ d, HasDerivAt (fun s ↦ I s - κ / 4 * ∑ j, m j * u j s ^ 2) d v ∧ 0 ≤ d := by
    intro v _ hv g
    have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
    have d1 : ∀ j ∈ Finset.univ, HasDerivAt (fun s ↦ m j * u j s ^ 2)
        (m j * ((2:ℕ) * u j v ^ (2 - 1) * uTG m D a L j (plan v) v)) v := fun j _ ↦
      (((hu j).2.2 v hv g).fun_pow 2).const_mul (m j)
    have d2 := (hI.2.2 v hv g).fun_sub ((HasDerivAt.fun_sum d1).const_mul (κ / 4))
    refine ⟨_, d2, ?_⟩
    have h1 : κ / 4 * ∑ j, m j * ((2:ℕ) * u j v ^ (2 - 1) * uTG m D a L j (plan v) v)
        = part m (plan v) a fun l ↦
          κ / 2 * dot m (fun j ↦ 2 * min (D v l j) L) fun j ↦ u j v := by
      rw [part_const_mul, ← sum_part, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [uTG]
      push_cast
      ring
    rw [h1]
    exact sub_nonneg.2 (h.part_mono _ a fun l _ ↦ h.pay_point a l hr hκ0 hκ hL hv'
      (fun j ↦ h.uT_nonneg hL0.le (hu j) hv') fun j ↦ h.uT_le (hu j) hv')
  have := h.mono le_rfl ht.1 ht.2 hc hd
  have h0 : ∑ j, m j * u j 0 ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [(hu j).1]; ring
  simp only [hI.1, h0] at this
  linarith

/-- The coupling lemma: hits of the rows `b` and `l` close the pair `bl`. -/
theorem coupling (h : Core m T plan D H) (b l : ι) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hpos : 0 < H T b l) : 2 * dot m (D t l) (D T b) ≤ -Real.log (H T b l) := by
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  have h1 := Real.log_le_log hpos (h.H_le_exp hT b l)
  rw [Real.log_exp] at h1
  have h2 : dot m (D t l) (D T b) ≤ dot m (D T l) (D T b) :=
    h.dot_mono (h.D_nonneg ht l) (h.D_nonneg hT b) (h.D_mono ht.1 ht.2 le_rfl l) fun _ ↦ le_rfl
  rw [dot_comm m (D T l)] at h2
  linarith

end Core

end TriangleGame.GroupModel
