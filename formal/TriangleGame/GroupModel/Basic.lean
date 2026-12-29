module

public import TriangleGame.GroupModel.Calc
public import TriangleGame.GroupModel.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Elementary facts about the group model (normalised to `β = 2`)

`Core m T plan D H` is a play with `β = 2` and total mass `∑ m k < 1`. (The missing mass
`1 - ∑ m k = ζ²` is the "untouched group" of the paper.) All statements are proved by looking at the
derivative of a suitable continuous function of the time.
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `⟨u, v⟩ = ∑ m_k u_k v_k`. -/
def dot (m : ι → ℝ) (u v : ι → ℝ) : ℝ := ∑ k, m k * (u k * v k)

theorem dot_comm (m u v : ι → ℝ) : dot m u v = dot m v u := by
  simp only [dot, mul_comm (u _)]

theorem S_eq (m : ι → ℝ) (D H : ι → ι → ℝ) (a b : ι) :
    S m D H a b = dot m (D a) (H b) + dot m (D b) (H a) := by
  simp only [S, dot, ← Finset.sum_add_distrib, mul_add]

theorem S_symm (m : ι → ℝ) (D H : ι → ι → ℝ) (a b : ι) : S m D H a b = S m D H b a := by
  rw [S_eq, S_eq, add_comm]

theorem speed_nonneg (p : ι × ι) (k l : ι) : 0 ≤ speed p k l := by
  unfold speed; split_ifs <;> norm_num

theorem speed_symm (p : ι × ι) (k l : ι) : speed p k l = speed p l k := by
  unfold speed
  congr 1
  apply propext
  tauto

/-- The speed of the level `x_a`. -/
def lspeed (m : ι → ℝ) (p : ι × ι) (a : ι) : ℝ := ∑ k, m k * speed p a k

/-- A sum over the partners `l` of `a` in the present play. -/
def part (m : ι → ℝ) (p : ι × ι) (a : ι) (F : ι → ℝ) : ℝ := ∑ l, m l * (speed p a l * F l)

/-- A play of the group model with `β = 2` and total mass less than `1`. -/
structure Core (m : ι → ℝ) (T : ℝ) (plan : ℝ → ι × ι) (D H : ℝ → ι → ι → ℝ) : Prop
    extends IsPlay 2 m T plan D H where
  T_nonneg : 0 ≤ T
  m_pos : ∀ k, 0 < m k
  m_sum : ∑ k, m k < 1

/-- `Good t`: the rules hold at the time `t`. -/
def Good (m : ι → ℝ) (plan : ℝ → ι × ι) (D H : ℝ → ι → ι → ℝ) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 t, plan s = plan t) ∧
    0 < H t (plan t).1 (plan t).2 ∧
    (∀ k l, HasDerivAt (fun s ↦ D s k l) (speed (plan t) k l) t) ∧
    (∀ k l, HasDerivAt (fun s ↦ H s k l)
      (-2 * sqSpeed m (D t) (plan t) k l * H t k l
        - speed (plan t) k l * (2 * max (1 - S m (D t) (H t) k l) 0)) t)

namespace Core

variable {m : ι → ℝ} {T : ℝ} {plan : ℝ → ι × ι} {D H : ℝ → ι → ι → ℝ}

theorem part_nonneg (h : Core m T plan D H) (p : ι × ι) (a : ι) {F : ι → ℝ}
    (hF : ∀ l, 0 < speed p a l → 0 ≤ F l) : 0 ≤ part m p a F := by
  refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (h.m_pos l).le ?_
  rcases (speed_nonneg p a l).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_nonneg h0.le (hF l h0)

theorem part_mono (h : Core m T plan D H) (p : ι × ι) (a : ι) {F G : ι → ℝ}
    (hF : ∀ l, 0 < speed p a l → F l ≤ G l) : part m p a F ≤ part m p a G := by
  refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (h.m_pos l).le
  rcases (speed_nonneg p a l).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (hF l h0) h0.le

/-- Monotonicity from the sign of the derivative at the good times. -/
theorem mono (h : Core m T plan D H) {F : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ u ∈ Ioo s t, u ∈ Ioo 0 T → Good m plan D H u → ∃ d, HasDerivAt F d u ∧ 0 ≤ d) :
    F s ≤ F t := by
  obtain ⟨B, hB, hr⟩ := h.rules
  refine mono_of_deriv hB hst (hF.mono (Icc_subset_Icc hs ht)) fun u hu huB ↦ ?_
  have hu' : u ∈ Ioo 0 T := ⟨hs.trans_lt hu.1, hu.2.trans_le ht⟩
  exact hd u hu hu' (hr u hu' huB)

/-- Primitives of functions of the time that depend on the present play. -/
theorem acc (h : Core m T plan D H) (G : ι × ι → ℝ → ℝ) (hG : ∀ p, ContinuousOn (G p) (Icc 0 T)) :
    ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ ContinuousOn Φ (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, Good m plan D H t → HasDerivAt Φ (G (plan t) t) t := by
  classical
  obtain ⟨B, hB, hr⟩ := h.rules
  have hC : ∀ p, ∃ C, ∀ t ∈ Icc 0 T, |G p t| ≤ C := fun p ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG p)
    exact ⟨C, hC⟩
  choose C hC using hC
  -- times that are good but in `B` are harmless: remove them from `B`
  let B' : Set ℝ := {t ∈ B | ¬ Good m plan D H t}
  have hB' : B'.Finite := hB.subset fun t ht ↦ ht.1
  have hgood : ∀ t ∈ Ioo 0 T, t ∉ B' → Good m plan D H t := fun t ht htB ↦ by
    by_cases h1 : t ∈ B
    · by_contra h2; exact htB ⟨h1, h2⟩
    · exact hr t ht h1
  have h1 : ∀ t ∈ Ioo 0 T, t ∉ B' → ContinuousAt (fun t ↦ G (plan t) t) t := fun t ht htB ↦ by
    have h3 : ContinuousAt (G (plan t)) t := (hG _).continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact h3.congr ((hgood t ht htB).1.mono fun s hs ↦ by simp only [hs])
  have h2 : ∀ t ∈ Icc 0 T, |G (plan t) t| ≤ ∑ p, |C p| := fun t ht ↦ by
    refine (hC (plan t) t ht).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun p ↦ |C p|) (fun p _ ↦ abs_nonneg _) (Finset.mem_univ _)
  obtain ⟨Φ, h3, h4, h5⟩ := exists_acc hB' h.T_nonneg h1 h2
  exact ⟨Φ, h3, h4, fun t ht hg ↦ h5 t ht fun h ↦ h.2 hg⟩

theorem level_cont (h : Core m T plan D H) (a : ι) :
    ContinuousOn (fun t ↦ level m (D t) a) (Icc 0 T) :=
  continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (h.D_cont a k)

theorem level_deriv (_h : Core m T plan D H) {t : ℝ} (g : Good m plan D H t) (a : ι) :
    HasDerivAt (fun t ↦ level m (D t) a) (lspeed m (plan t) a) t := by
  unfold level lspeed
  exact HasDerivAt.fun_sum fun k _ ↦ (g.2.2.1 a k).const_mul (m k)

theorem level_zero (h : Core m T plan D H) (a : ι) : level m (D 0) a = 0 := by
  simp [level, h.D_zero]

theorem dot_cont (_h : Core m T plan D H) {u v : ℝ → ι → ℝ}
    (hu : ∀ k, ContinuousOn (fun t ↦ u t k) (Icc 0 T))
    (hv : ∀ k, ContinuousOn (fun t ↦ v t k) (Icc 0 T)) :
    ContinuousOn (fun t ↦ dot m (u t) (v t)) (Icc 0 T) :=
  continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul ((hu k).mul (hv k))

theorem S_cont (h : Core m T plan D H) (a b : ι) :
    ContinuousOn (fun t ↦ S m (D t) (H t) a b) (Icc 0 T) := by
  simp only [S_eq]
  exact (h.dot_cont (h.D_cont a) (h.H_cont b)).add (h.dot_cont (h.D_cont b) (h.H_cont a))

theorem D_mono (h : Core m T plan D H) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (k l : ι) :
    D s k l ≤ D t k l :=
  h.mono hs hst ht (h.D_cont k l) fun _ _ _ g ↦ ⟨_, g.2.2.1 k l, speed_nonneg _ _ _⟩

theorem D_nonneg (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (k l : ι) : 0 ≤ D t k l := by
  have := h.D_mono le_rfl ht.1 ht.2 k l
  rwa [h.D_zero] at this

theorem D_symm (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (k l : ι) :
    D t k l = D t l k := by
  have key : ∀ k l, D t k l ≤ D t l k := fun k l ↦ by
    have := h.mono (F := fun t ↦ D t l k - D t k l) le_rfl ht.1 ht.2
      ((h.D_cont l k).sub (h.D_cont k l)) fun u _ _ g ↦
        ⟨_, (g.2.2.1 l k).fun_sub (g.2.2.1 k l), by rw [speed_symm]; simp⟩
    simp only [h.D_zero] at this
    linarith
  exact le_antisymm (key k l) (key l k)

theorem level_nonneg (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (a : ι) :
    0 ≤ level m (D t) a :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (h.m_pos k).le (h.D_nonneg ht a k)

theorem level_mono (h : Core m T plan D H) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (a : ι) : level m (D s) a ≤ level m (D t) a :=
  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h.D_mono hs hst ht a k) (h.m_pos k).le

theorem sqSpeed_symm (m : ι → ℝ) (D : ι → ι → ℝ) (p : ι × ι) (k l : ι) :
    sqSpeed m D p k l = sqSpeed m D p l k := by
  unfold sqSpeed
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem sqSpeed_nonneg (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (p : ι × ι) (k l : ι) :
    0 ≤ sqSpeed m (D t) p k l :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (h.m_pos j).le
    (add_nonneg (mul_nonneg (speed_nonneg _ _ _) (h.D_nonneg ht _ _))
      (mul_nonneg (h.D_nonneg ht _ _) (speed_nonneg _ _ _)))

theorem H_symm (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (k l : ι) :
    H t k l = H t l k := by
  have := h.mono (F := fun t ↦ -(H t k l - H t l k) ^ 2) le_rfl ht.1 ht.2
    (by have c1 := h.H_cont k l; have c2 := h.H_cont l k; fun_prop) fun u _ hu g ↦ by
      refine ⟨_, (((g.2.2.2 k l).fun_sub (g.2.2.2 l k)).fun_pow 2).fun_neg, ?_⟩
      rw [speed_symm _ l k, S_symm _ _ _ l k, sqSpeed_symm m _ _ l k]
      have h1 := h.sqSpeed_nonneg ⟨hu.1.le, hu.2.le⟩ (plan u) k l
      generalize sqSpeed m (D u) (plan u) k l = q at h1 ⊢
      generalize speed (plan u) k l * (2 * max (1 - S m (D u) (H u) k l) 0) = R
      have h2 := mul_nonneg h1 (sq_nonneg (H u k l - H u l k))
      push_cast
      nlinarith
  simp only [h.H_zero] at this
  have h2 : (H t k l - H t l k) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h2)

end Core

/-- The square of the negative part is differentiable. -/
theorem hasDerivAt_negPart_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (min x 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have : (fun x : ℝ ↦ x ^ 2) =ᶠ[𝓝 x] fun x ↦ (min x 0) ^ 2 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [min_eq_left (le_of_lt hy)]
    rw [min_eq_left hx.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ this.symm
    simpa using hasDerivAt_pow 2 x
  · simp only [min_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO]
    simp only [min_self, sub_zero, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun x : ℝ ↦ x ^ 2) ?_ ?_
    · refine Asymptotics.isBigO_of_le _ fun y ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      rcases le_total y 0 with hy | hy
      · rw [min_eq_left hy]
      · rw [min_eq_right hy]; simpa using sq_nonneg y
    · simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num)
  · have : (fun _ : ℝ ↦ (0:ℝ)) =ᶠ[𝓝 x] fun x ↦ (min x 0) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [min_eq_right (le_of_lt hy)]; norm_num
    rw [min_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq this.symm

theorem HasDerivAt.negPart_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (min (f t) 0) ^ 2) (2 * min (f x) 0 * f') x :=
  (hasDerivAt_negPart_sq (f x)).comp x hf

namespace Core

variable {m : ι → ℝ} {T : ℝ} {plan : ℝ → ι × ι} {D H : ℝ → ι → ι → ℝ}

/-- Only open pairs are played. -/
theorem H_pos_of_speed (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T)
    (g : Good m plan D H t) {k l : ι} (hs : 0 < speed (plan t) k l) : 0 < H t k l := by
  unfold speed at hs
  split_ifs at hs with hc
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact g.2.1
    · rw [h.H_symm ht]; exact g.2.1
  · exact absurd hs (lt_irrefl _)

theorem H_nonneg (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (k l : ι) : 0 ≤ H t k l := by
  have := h.mono (F := fun t ↦ -(min (H t k l) 0) ^ 2) le_rfl ht.1 ht.2
    (by have c1 := h.H_cont k l; fun_prop) fun u _ hu g ↦ by
      refine ⟨_, (HasDerivAt.negPart_sq (g.2.2.2 k l)).fun_neg, ?_⟩
      have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
      have h1 := h.sqSpeed_nonneg hu' (plan u) k l
      have h5 := fun h4 ↦ h.H_pos_of_speed hu' g (k := k) (l := l) h4
      have h6 := speed_nonneg (plan u) k l
      generalize sqSpeed m (D u) (plan u) k l = q at h1 ⊢
      generalize speed (plan u) k l = v at h5 h6 ⊢
      generalize 2 * max (1 - S m (D u) (H u) k l) 0 = R
      rcases le_total 0 (H u k l) with h2 | h2
      · rw [min_eq_right h2]; simp
      · rw [min_eq_left h2]
        have h3 : v = 0 := by
          refine le_antisymm (not_lt.1 fun h4 ↦ ?_) h6
          exact absurd (h5 h4) (not_lt.2 h2)
        rw [h3]
        have := mul_nonneg h1 (sq_nonneg (H u k l))
        nlinarith
  simp only [h.H_zero] at this
  have h2 : (min (H t k l) 0) ^ 2 = 0 :=
    le_antisymm (by have h1 : min (1:ℝ) 0 = 0 := by norm_num
                    rw [h1] at this; linarith) (sq_nonneg _)
  have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
  exact min_eq_right_iff.1 h3

theorem H_anti (h : Core m T plan D H) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (k l : ι) :
    H t k l ≤ H s k l := by
  have := h.mono (F := fun t ↦ -H t k l) hs hst ht (h.H_cont k l).neg fun u _ hu g ↦
    ⟨_, (g.2.2.2 k l).fun_neg, by
      have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
      have h1 := mul_nonneg (h.sqSpeed_nonneg hu' (plan u) k l) (h.H_nonneg hu' k l)
      have h2 := mul_nonneg (speed_nonneg (plan u) k l)
        (le_max_right (1 - S m (D u) (H u) k l) 0)
      linarith⟩
  linarith

theorem H_le_one (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (k l : ι) : H t k l ≤ 1 := by
  have := h.H_anti le_rfl ht.1 ht.2 k l
  rwa [h.H_zero] at this

/-- The derivative of `(D²)_{kl}`. -/
theorem sq_deriv (_h : Core m T plan D H) {t : ℝ} (g : Good m plan D H t) (k l : ι) :
    HasDerivAt (fun t ↦ dot m (D t k) (D t l)) (sqSpeed m (D t) (plan t) k l) t := by
  unfold dot sqSpeed
  exact HasDerivAt.fun_sum fun j _ ↦ ((g.2.2.1 k j).fun_mul (g.2.2.1 l j)).const_mul (m j)

/-- `H_{kl} ≤ exp (-2 (D²)_{kl})`. -/
theorem H_le_exp (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) (k l : ι) :
    H t k l ≤ Real.exp (-(2 * dot m (D t k) (D t l))) := by
  have := h.mono (F := fun t ↦ -(H t k l * Real.exp (2 * dot m (D t k) (D t l)))) le_rfl ht.1 ht.2
    ((h.H_cont k l).mul (continuousOn_const.mul
      (h.dot_cont (h.D_cont k) (h.D_cont l))).rexp).neg fun u _ hu g ↦
    ⟨_, ((g.2.2.2 k l).fun_mul ((h.sq_deriv g k l).const_mul 2).exp).fun_neg, by
      have h2 := mul_nonneg (mul_nonneg (speed_nonneg (plan u) k l)
        (le_max_right (1 - S m (D u) (H u) k l) 0))
        (Real.exp_pos (2 * dot m (D u k) (D u l))).le
      nlinarith⟩
  have h0 : dot m (D 0 k) (D 0 l) = 0 := by simp [dot, h.D_zero]
  simp only [h.H_zero, h0, mul_zero, Real.exp_zero, mul_one] at this
  rw [Real.exp_neg, ← div_eq_mul_inv 1 _ |>.trans (one_mul _), le_div_iff₀ (Real.exp_pos _)]
  linarith

end Core

end TriangleGame.GroupModel
