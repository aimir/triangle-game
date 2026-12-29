module

public import TriangleGame.GroupModel.Sound5

/-!
# Near the axes

This is Lemma "axis" of the paper: `1 - S_{ab} > 0.36 e_{ab}` if (H) holds and `e_{ab} ≤ 1/256`.

The proof follows the paper, with one change. The paper has a lower bound with a square root and an
exponential function, optimised by a computer over 400 × 400 boxes. Here every estimate with a square
root is written with a free multiplier (`2xy ≤ μ x² + y²/μ`), and `1 - exp (-u)` is replaced by one of
its tangents. For fixed multipliers the bound is concave in each variable, so its minimum over a box
is at a corner. Six boxes are enough.
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hits of the row `b` on `j`, where a partner `l` counts with the weight `φ l`. -/
def vG (m : ι → ℝ) (D : ℝ → ι → ι → ℝ) (φ : ι → ℝ) (b j : ι) (p : ι × ι) (t : ℝ) : ℝ :=
  part m p b fun l ↦ φ l * (2 * D t l j)

/-- Own forced closings of the row `b`, where a partner `l` counts with the weight `φ l`. -/
def wG (m : ι → ℝ) (D H : ℝ → ι → ι → ℝ) (φ : ι → ℝ) (b j : ι) (p : ι × ι) (t : ℝ) : ℝ :=
  vG m D φ b j p t * H t b j

/-- The estimate for one vertex `j`. -/
theorem axis_point {p g r c z n nN rb f cF v uT uN E ℓ μ1 μ2 μ3 : ℝ} (hp : r ≤ 2 * p)
    (hp0 : 0 ≤ p) (hz : z = 1 - r - c) (hfz : f ≤ z) (hf0 : 0 ≤ f)
    (hr0 : 0 ≤ r) (hn : n = nN + f * rb + cF) (hng : n ≤ 1 - g) (hg0 : 0 ≤ g) (hN0 : 0 ≤ nN)
    (hrb0 : 0 ≤ rb) (hrb : rb ≤ 1) (hF0 : 0 ≤ cF) (hT0 : 0 ≤ uT) (hU0 : 0 ≤ uN)
    (hc : c ≤ 1 - Real.exp (-(uT + uN))) (hE0 : 0 ≤ E)
    (hE : ∀ u, 1 - Real.exp (-u) ≤ 1 - E * (1 + ℓ) + E * u)
    (hμ1 : 0 < μ1) (hμ2 : 0 < μ2) (hμ3 : 0 < μ3) (hv : cF ^ 2 / 2 ≤ v - cF) :
    n - 2 * z - (1 - E * (1 + ℓ) + E / (2 * μ1)) * nN - (E * μ1 + μ2) / 2 * uT ^ 2
      - (E + μ3 / 2) * uN - (1 / μ2 + 1 / μ3) * (v - cF) ≤ 2 * (p * (1 - g)) := by
  have hn0 : 0 ≤ n := by
    rw [hn]; exact add_nonneg (add_nonneg hN0 (mul_nonneg hf0 hrb0)) hF0
  have hn1 : n ≤ 1 := by linarith
  have hc1 : c ≤ 1 := hc.trans (by linarith [Real.exp_pos (-(uT + uN))])
  have hcu : c ≤ uT + uN := by
    have := Real.add_one_le_exp (-(uT + uN))
    linarith
  have h1 : r * n ≤ 2 * (p * (1 - g)) := by
    calc r * n ≤ (2 * p) * n := mul_le_mul_of_nonneg_right hp hn0
      _ ≤ (2 * p) * (1 - g) := mul_le_mul_of_nonneg_left hng (by linarith)
      _ = _ := by ring
  refine le_trans ?_ h1
  have h2 : r * n = n - z * n - c * nN - c * (f * rb) - c * cF := by
    rw [hz]; nth_rewrite 2 [hn]; nth_rewrite 1 [hn]; rw [hn]; ring
  rw [h2]
  have h3 : z * n ≤ z := mul_le_of_le_one_right (hf0.trans hfz) hn1
  have h4 : c * (f * rb) ≤ z := by
    have h5 : f * rb ≤ f := mul_le_of_le_one_right hf0 hrb
    have h6 := mul_le_of_le_one_left (mul_nonneg hf0 hrb0) hc1
    linarith
  -- the part `nN`
  have hfr := mul_nonneg hf0 hrb0
  have hN1 : nN ≤ 1 := by linarith
  have h7 : uT * nN ≤ μ1 / 2 * uT ^ 2 + 1 / (2 * μ1) * nN := by
    have e1 : 0 ≤ (μ1 * uT - nN) ^ 2 / (2 * μ1) := by positivity
    have e2 : (μ1 * uT - nN) ^ 2 / (2 * μ1) = μ1 / 2 * uT ^ 2 - uT * nN + 1 / (2 * μ1) * nN ^ 2 := by
      field_simp; ring
    have e3 : nN ^ 2 ≤ nN := by nlinarith
    have e4 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ 1 / (2 * μ1))
    linarith
  have h8 : uN * nN ≤ uN := mul_le_of_le_one_right hU0 hN1
  have h9 : c * nN ≤ (1 - E * (1 + ℓ) + E / (2 * μ1)) * nN + E * μ1 / 2 * uT ^ 2 + E * uN := by
    have e1 := mul_le_mul_of_nonneg_right (hc.trans (hE _)) hN0
    have e2 := mul_le_mul_of_nonneg_left (add_le_add h7 h8) hE0
    have e3 : E / (2 * μ1) = E * (1 / (2 * μ1)) := by ring
    rw [e3]
    linarith
  -- the part `cF`
  have h10 : c * cF ≤ μ2 / 2 * uT ^ 2 + 1 / (2 * μ2) * cF ^ 2 + (μ3 / 2 * uN
      + 1 / (2 * μ3) * cF ^ 2) := by
    set y := min 1 uN with hy
    have hy0 : 0 ≤ y := le_min zero_le_one hU0
    have e1 : c ≤ uT + y := by
      rcases min_choice 1 uN with h | h <;> rw [hy, h] <;> linarith
    have e2 : y ^ 2 ≤ uN := by
      have := mul_le_mul (min_le_left 1 uN) (min_le_right 1 uN) hy0 zero_le_one
      calc y ^ 2 = y * y := sq y
        _ ≤ 1 * uN := this
        _ = uN := one_mul _
    have e3 : uT * cF ≤ μ2 / 2 * uT ^ 2 + 1 / (2 * μ2) * cF ^ 2 := by
      have k1 : 0 ≤ (μ2 * uT - cF) ^ 2 / (2 * μ2) := by positivity
      have k2 : (μ2 * uT - cF) ^ 2 / (2 * μ2)
          = μ2 / 2 * uT ^ 2 - uT * cF + 1 / (2 * μ2) * cF ^ 2 := by field_simp; ring
      linarith
    have e4 : y * cF ≤ μ3 / 2 * y ^ 2 + 1 / (2 * μ3) * cF ^ 2 := by
      have k1 : 0 ≤ (μ3 * y - cF) ^ 2 / (2 * μ3) := by positivity
      have k2 : (μ3 * y - cF) ^ 2 / (2 * μ3)
          = μ3 / 2 * y ^ 2 - y * cF + 1 / (2 * μ3) * cF ^ 2 := by field_simp; ring
      linarith
    have e5 := mul_le_mul_of_nonneg_right e1 hF0
    have e6 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ μ3 / 2)
    linarith
  have h11 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1 / μ2 + 1 / μ3)
  have h12 : (1 / μ2 + 1 / μ3) * (cF ^ 2 / 2) = 1 / (2 * μ2) * cF ^ 2 + 1 / (2 * μ3) * cF ^ 2 := by
    field_simp
  linarith

namespace Core

variable {m : ι → ℝ} {T : ℝ} {plan : ℝ → ι × ι} {D H : ℝ → ι → ι → ℝ}

/-- The sum of all closings that the plays of the row cause. -/
theorem closed_sum (h : Core m T plan D H) (a : ι) {I : ℝ → ℝ} {c r : ι → ℝ → ℝ}
    (hI : IsAcc m T plan D H (payG m D H a) I)
    (hc : ∀ j, IsAcc m T plan D H (cG m D H a j) (c j))
    (hr : ∀ j, IsAcc m T plan D H (rG m D H a j) (r j)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    2 * level m (D t) a - level m (D t) a ^ 2 + 2 * I t ≤ ∑ j, m j * (r j t + c j t) := by
  have := h.mono (F := fun t ↦ ∑ j, m j * (r j t + c j t)
      - (2 * level m (D t) a - level m (D t) a ^ 2) - 2 * I t) le_rfl ht.1 ht.2 ?_
    fun v _ hv g ↦ ?_
  · simp only [(hc _).1, (hr _).1, hI.1, h.level_zero] at this
    simp only [mul_zero, add_zero, Finset.sum_const_zero] at this
    norm_num at this
    linarith
  · refine ((continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
      ((hr j).2.1.add (hc j).2.1)).sub ((continuousOn_const.mul (h.level_cont a)).sub
      ((h.level_cont a).pow 2))).sub (continuousOn_const.mul hI.2.1)
  · refine ⟨_, ((HasDerivAt.fun_sum fun j _ ↦
      (((hr j).2.2 v hv g).fun_add ((hc j).2.2 v hv g)).const_mul (m j)).fun_sub
      (((h.level_deriv g a).const_mul 2).fun_sub ((h.level_deriv g a).fun_pow 2))).fun_sub
      ((hI.2.2 v hv g).const_mul 2), ?_⟩
    set p := plan v
    set x := level m (D v) a
    have h1 : ∑ j, m j * (rG m D H a j p v + cG m D H a j p v)
        = part m p a fun l ↦ 2 * (1 - S m (D v) (H v) a l) + dot m (fun j ↦ 2 * D v l j) (H v a) := by
      rw [part_add, ← sum_part, part, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [rG, cG]; ring
    have h2 : 2 * lspeed m p a - ((2:ℕ) : ℝ) * x ^ (2 - 1) * lspeed m p a + 2 * payG m D H a p v
        = part m p a fun l ↦ 2 * (1 - S m (D v) (H v) a l) + dot m (fun j ↦ 2 * D v l j) (H v a) := by
      have h3 : ∀ l, 2 * (1 - S m (D v) (H v) a l) + dot m (fun j ↦ 2 * D v l j) (H v a)
          = (2 - 2 * x) + 2 * (x - dot m (D v a) (H v l)) := fun l ↦ by
        have : dot m (fun j ↦ 2 * D v l j) (H v a) = 2 * dot m (D v l) (H v a) := by
          simp only [dot, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this, S_eq]; ring
      simp only [h3]
      rw [part_add, part_const, part_const_mul]
      simp only [payG]
      push_cast
      simp only [pow_one]
      ring
    rw [h1, ← h2]
    push_cast
    simp only [pow_one]
    linarith

/-- Free closings and Maker's edges. -/
theorem r_le (h : Core m T plan D H) (a j : ι) {r : ℝ → ℝ}
    (hr : IsAcc m T plan D H (rG m D H a j) r) {t : ℝ} (ht : t ∈ Icc 0 T) : r t ≤ 2 * D t a j := by
  have := h.mono (F := fun t ↦ 2 * D t a j - r t) le_rfl ht.1 ht.2
    ((continuousOn_const.mul (h.D_cont a j)).sub hr.2.1) fun v _ hv g ↦ by
      refine ⟨_, ((g.2.2.1 a j).const_mul 2).fun_sub (hr.2.2 v hv g), ?_⟩
      have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
      have h1 : 0 ≤ S m (D v) (H v) a j := by
        rw [S_eq]; exact add_nonneg (h.A_nonneg hv' a j) (h.A_nonneg hv' j a)
      have h2 := mul_nonneg (speed_nonneg (plan v) a j) h1
      simp only [rG]
      linarith
  simp only [hr.1, h.D_zero] at this
  linarith

/-- Own forced closings against own hits. -/
theorem c_le_exp (h : Core m T plan D H) (a j : ι) {L : ℝ} {c uT uN : ℝ → ℝ}
    (hc : IsAcc m T plan D H (cG m D H a j) c)
    (huT : IsAcc m T plan D H (uTG m D a L j) uT) (huN : IsAcc m T plan D H (uNG m D a L j) uN)
    {t : ℝ} (ht : t ∈ Icc 0 T) : c t ≤ 1 - Real.exp (-(uT t + uN t)) := by
  have e1 : ∀ v, uTG m D a L j (plan v) v + uNG m D a L j (plan v) v
      = part m (plan v) a fun l ↦ 2 * D v l j := by
    intro v
    rw [uTG, uNG, ← part_add]
    congr 1
    ext l
    rcases le_total (D v l j) L with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
  have key : ∀ s ∈ Icc 0 T, H s a j * Real.exp (uT s + uN s) ≤ 1 := by
    intro s hs
    have := h.mono (F := fun t ↦ -(H t a j * Real.exp (uT t + uN t))) le_rfl hs.1 hs.2
      ((h.H_cont a j).mul (huT.2.1.add huN.2.1).rexp).neg fun v _ hv g ↦ by
        refine ⟨_, ((g.2.2.2 a j).fun_mul
          ((huT.2.2 v hv g).fun_add (huN.2.2 v hv g)).exp).fun_neg, ?_⟩
        have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
        rw [e1, part_const_mul]
        have h1 := h.H_deriv_le hv' (plan v) a j
        have h2 := mul_nonneg (speed_nonneg (plan v) a j) (mul_nonneg zero_le_two
          (le_max_right (1 - S m (D v) (H v) a j) 0))
        have h3 := (Real.exp_pos (uT v + uN v)).le
        generalize -2 * sqSpeed m (D v) (plan v) a j * H v a j - speed (plan v) a j *
          (2 * max (1 - S m (D v) (H v) a j) 0) = X at *
        have h4 : X ≤ -(2 * part m (plan v) a (fun l ↦ D v l j) * H v a j) := by linarith
        have h5 := mul_le_mul_of_nonneg_right h4 h3
        linarith
    simp only [huT.1, huN.1, h.H_zero, add_zero, Real.exp_zero] at this
    linarith
  have := h.mono (F := fun t ↦ -Real.exp (-(uT t + uN t)) - c t) le_rfl ht.1 ht.2
    (((huT.2.1.add huN.2.1).neg.rexp).neg.sub hc.2.1) fun v _ hv g ↦ by
      refine ⟨_, (((huT.2.2 v hv g).fun_add (huN.2.2 v hv g)).fun_neg.exp.fun_neg).fun_sub
        (hc.2.2 v hv g), ?_⟩
      have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
      rw [e1]
      simp only [cG]
      have h1 : 0 ≤ part m (plan v) a fun l ↦ 2 * D v l j :=
        h.part_nonneg _ a fun l _ ↦ mul_nonneg zero_le_two (h.D_nonneg hv' l j)
      have h2 : H v a j ≤ Real.exp (-(uT v + uN v)) := by
        rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
        exact key v hv'
      have h3 := mul_le_mul_of_nonneg_left h2 h1
      linarith
  simp only [huT.1, huN.1, hc.1, add_zero, neg_zero, Real.exp_zero] at this
  linarith

section Weighted

variable {f : ι → ℝ} {b : ι}

theorem exists_vw (h : Core m T plan D H) (f : ι → ℝ) (b j : ι) :
    (∃ v, IsAcc m T plan D H (vG m D f b j) v) ∧ ∃ w, IsAcc m T plan D H (wG m D H f b j) w := by
  have c1 : ∀ p, ContinuousOn (vG m D f b j p) (Icc 0 T) := fun p ↦
    h.part_cont p b fun l ↦ by have := h.D_cont l j; fun_prop
  exact ⟨h.exists_isAcc _ c1, h.exists_isAcc _ fun p ↦ (c1 p).mul (h.H_cont b j)⟩

/-- The three facts about the weighted closings of one vertex. -/
theorem weighted_point (h : Core m T plan D H) (hH : Hyp m T D H) (hf0 : ∀ l, 0 ≤ f l)
    (hf1 : ∀ l, f l ≤ 1) (j : ι) {c r v w : ℝ → ℝ} (hc : IsAcc m T plan D H (cG m D H b j) c)
    (hr : IsAcc m T plan D H (rG m D H b j) r) (hv : IsAcc m T plan D H (vG m D f b j) v)
    (hw : IsAcc m T plan D H (wG m D H f b j) w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ w t ∧ w t ≤ c t ∧ w t ^ 2 / 2 ≤ v t - w t := by
  have p1 : ∀ s ∈ Icc 0 T, 0 ≤ vG m D f b j (plan s) s := fun s hs ↦
    h.part_nonneg _ b fun l _ ↦ mul_nonneg (hf0 l) (mul_nonneg zero_le_two (h.D_nonneg hs l j))
  have p2 : ∀ s ∈ Icc 0 T, w s ≤ c s := by
    intro s hs
    have := h.mono (F := fun t ↦ c t - w t) le_rfl hs.1 hs.2 (hc.2.1.sub hw.2.1) fun u _ hu g ↦ by
      refine ⟨_, (hc.2.2 u hu g).fun_sub (hw.2.2 u hu g), ?_⟩
      have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
      simp only [cG, wG, vG, ← sub_mul]
      refine mul_nonneg (sub_nonneg.2 (h.part_mono _ b fun l _ ↦ ?_)) (h.H_nonneg hu' b j)
      exact mul_le_of_le_one_left (mul_nonneg zero_le_two (h.D_nonneg hu' l j)) (hf1 l)
    simp only [hc.1, hw.1] at this
    linarith
  refine ⟨?_, p2 t ht, ?_⟩
  · have := h.mono le_rfl ht.1 ht.2 hw.2.1 fun u _ hu g ↦ ⟨_, hw.2.2 u hu g,
      mul_nonneg (p1 u ⟨hu.1.le, hu.2.le⟩) (h.H_nonneg ⟨hu.1.le, hu.2.le⟩ b j)⟩
    rwa [hw.1] at this
  · have hcont : ContinuousOn (fun t ↦ v t - w t - 1 / 2 * w t ^ 2) (Icc 0 T) := by
      have c1 := hv.2.1
      have c2 := hw.2.1
      fun_prop
    have := h.mono (F := fun t ↦ v t - w t - 1 / 2 * w t ^ 2) le_rfl ht.1 ht.2
      hcont fun u _ hu g ↦ by
        refine ⟨_, ((hv.2.2 u hu g).fun_sub (hw.2.2 u hu g)).fun_sub
          (((hw.2.2 u hu g).fun_pow 2).const_mul (1 / 2)), ?_⟩
        have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
        have h1 := h.static_H b j hc hr hu'
        have h2 := h.r_nonneg hH b j hr hu'
        have h3 := p2 u hu'
        have h4 := h.H_nonneg hu' b j
        have h5 := h.H_le_one hu' b j
        have h6 : 0 ≤ 1 - H u b j - w u * H u b j := by nlinarith
        have h7 := mul_nonneg (p1 u hu') h6
        push_cast
        simp only [pow_one, wG]
        linarith
    simp only [hv.1, hw.1] at this
    norm_num at this
    linarith

/-- The sum of the closings with weight `1 - f`. -/
theorem sum_nN (h : Core m T plan D H) (hf1 : ∀ l, f l ≤ 1) {c r w : ι → ℝ → ℝ}
    (hc : ∀ j, IsAcc m T plan D H (cG m D H b j) (c j))
    (hr : ∀ j, IsAcc m T plan D H (rG m D H b j) (r j))
    (hw : ∀ j, IsAcc m T plan D H (wG m D H f b j) (w j)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j, m j * ((1 - f j) * r j t + c j t - w j t) ≤ 2 * ∑ j, m j * (D t b j * (1 - f j)) := by
  have := h.mono (F := fun t ↦ 2 * ∑ j, m j * (D t b j * (1 - f j))
      - ∑ j, m j * ((1 - f j) * r j t + c j t - w j t)) le_rfl ht.1 ht.2 ?_ fun u _ hu g ↦ ?_
  · simp only [(hc _).1, (hr _).1, (hw _).1, h.D_zero] at this
    norm_num at this
    linarith
  · exact (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
      ((h.D_cont b j).mul continuousOn_const))).sub (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul (((continuousOn_const.mul (hr j).2.1).add (hc j).2.1).sub (hw j).2.1))
  · refine ⟨_, ((HasDerivAt.fun_sum fun j _ ↦ ((g.2.2.1 b j).mul_const (1 - f j)).const_mul
      (m j)).const_mul 2).fun_sub (HasDerivAt.fun_sum fun j _ ↦
        ((((hr j).2.2 u hu g).const_mul (1 - f j)).fun_add ((hc j).2.2 u hu g)).fun_sub
          ((hw j).2.2 u hu g) |>.const_mul (m j)), ?_⟩
    have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
    set p := plan u
    have h1 : ∑ j, m j * ((1 - f j) * rG m D H b j p u + cG m D H b j p u - wG m D H f b j p u)
        = part m p b fun l ↦ (1 - f l) * (2 * (1 - S m (D u) (H u) b l))
          + dot m (fun j ↦ (1 - f l) * (2 * D u l j)) (H u b) := by
      rw [part_add, ← sum_part, part, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : part m p b (fun l ↦ (1 - f l) * (2 * D u l j))
          = part m p b (fun l ↦ 2 * D u l j) - vG m D f b j p u := by
        simp only [part, vG, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this]
      simp only [rG, cG, wG]
      ring
    have h2 : 2 * ∑ j, m j * (speed p b j * (1 - f j)) = part m p b fun l ↦ 2 * (1 - f l) := by
      rw [part_const_mul]; rfl
    rw [h1, h2]
    refine sub_nonneg.2 (h.part_mono _ b fun l _ ↦ ?_)
    have h3 : dot m (fun j ↦ (1 - f l) * (2 * D u l j)) (H u b)
        = (1 - f l) * (2 * dot m (D u l) (H u b)) := by
      simp only [dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h3, S_eq]
    have h4 := mul_nonneg (sub_nonneg.2 (hf1 l)) (h.A_nonneg hu' b l)
    linarith

/-- The sum of `v - w`. -/
theorem sum_vw (h : Core m T plan D H) (hf0 : ∀ l, 0 ≤ f l) (hf1 : ∀ l, f l ≤ 1)
    {r v w : ι → ℝ → ℝ}
    (hr : ∀ j, IsAcc m T plan D H (rG m D H b j) (r j))
    (hv : ∀ j, IsAcc m T plan D H (vG m D f b j) (v j))
    (hw : ∀ j, IsAcc m T plan D H (wG m D H f b j) (w j)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j, m j * (v j t - w j t) ≤ ∑ j, m j * (f j * r j t) + level m (D t) b ^ 2 := by
  have := h.mono (F := fun t ↦ ∑ j, m j * (f j * r j t) + level m (D t) b ^ 2
      - ∑ j, m j * (v j t - w j t)) le_rfl ht.1 ht.2 ?_ fun u _ hu g ↦ ?_
  · simp only [(hv _).1, (hr _).1, (hw _).1, h.level_zero] at this
    norm_num at this
    linarith
  · exact ((continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
      (continuousOn_const.mul (hr j).2.1)).add ((h.level_cont b).pow 2)).sub
        (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul ((hv j).2.1.sub (hw j).2.1))
  · refine ⟨_, ((HasDerivAt.fun_sum fun j _ ↦ (((hr j).2.2 u hu g).const_mul (f j)).const_mul
      (m j)).fun_add ((h.level_deriv g b).fun_pow 2)).fun_sub (HasDerivAt.fun_sum fun j _ ↦
        (((hv j).2.2 u hu g).fun_sub ((hw j).2.2 u hu g)).const_mul (m j)), ?_⟩
    have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
    set p := plan u
    have h1 : ∑ j, m j * (vG m D f b j p u - wG m D H f b j p u)
        = part m p b fun l ↦ dot m (fun j ↦ f l * (2 * D u l j)) (fun j ↦ 1 - H u b j) := by
      rw [← sum_part]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [wG, vG]
      ring
    have h2 : ∑ j, m j * (f j * rG m D H b j p u) = part m p b fun l ↦
        f l * (2 * (1 - S m (D u) (H u) b l)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [rG]
      ring
    have h3 : ((2:ℕ) : ℝ) * level m (D u) b ^ (2 - 1) * lspeed m p b
        = part m p b fun _ ↦ 2 * level m (D u) b := by
      rw [part_const]; push_cast; simp only [pow_one]
    rw [h1, h2, h3, ← part_add]
    refine sub_nonneg.2 (h.part_mono _ b fun l _ ↦ ?_)
    have h4 : dot m (fun j ↦ f l * (2 * D u l j)) (fun j ↦ 1 - H u b j)
        = f l * (2 * (level m (D u) l - dot m (D u l) (H u b))) := by
      simp only [dot, level, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h4, S_eq]
    have h5 := (h.level_lt_one l hu').le
    have h6 := h.A_le hu' b l
    have h7 := h.level_nonneg hu' b
    have h8 : f l * (2 * (level m (D u) l - dot m (D u l) (H u b)))
        ≤ f l * (2 * (1 - (dot m (D u b) (H u l) + dot m (D u l) (H u b)))
          + 2 * level m (D u) b) := by
      refine mul_le_mul_of_nonneg_left ?_ (hf0 l)
      linarith
    have h9 := mul_le_of_le_one_left (by linarith : 0 ≤ 2 * level m (D u) b) (hf1 l)
    linarith

end Weighted

end Core

end TriangleGame.GroupModel
