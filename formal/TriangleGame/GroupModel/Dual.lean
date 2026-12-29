module

public import TriangleGame.GroupModel.Pay

/-!
# The dual bound for one row

The multipliers of one row are collected in `Mult`. The theorem `Core.row_bound` is the interface
between the analysis and the certificate: it gives for every vertex `j` two numbers `V j`, `G j` whose
weighted sum is controlled from below (Lemma "dual" of the paper), and which are bounded from above by
two static quantities:

* `WB R κ N w q W` (`N` is the set of the classes in use): `W` bounds the gain from the own hits, when an open share of `1` is priced at `w`;
* `SB R ν x i w s`: `s` bounds the gain per play of the vertex itself, when closings are priced at `w`.

This replaces Lemma "ext" of the paper (the enumeration of extreme histories).
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Type*}

/-- The multipliers of one row: `e, s, w, n` are `η_a, σ_a, ω, ℓ^N` of the paper, and `al, el, ga` are
`α_i, ℓ_i, γ_i`; the classes `i` are the elements of the type `C`. -/
structure Mult (C : Type*) where
  e : ℝ
  s : ℝ
  w : ℝ
  n : ℝ
  al : C → ℝ
  el : C → ℝ
  ga : C → ℝ

/-- `K_i(t, A, ρ)` of the paper. -/
def Mult.K (R : Mult C) (ν : ℝ) (i : C) (t A ρ : ℝ) : ℝ :=
  -R.e - R.s * t + 2 * R.w * (t - A) - 2 * (1 - A - ρ) * R.al i + 2 * R.el i + 2 * ν * R.n

/-- `W` bounds the gain from the own hits. The function `Ψ` is an upper bound for
`∫_0^z max_i (α_i - w - (ℓ_i + σ + q γ_i) / y)⁺ dy`. -/
def WB (R : Mult C) (κ : ℝ) (N : Set C) (w q W : ℝ) : Prop :=
  ∃ σ c : ℝ, ∃ Ψ ψ : ℝ → ℝ, 0 ≤ σ ∧ σ ≤ R.n ∧ (∀ u, 0 ≤ u → σ * u - κ / 2 * R.w * u ^ 2 ≤ c) ∧
    (∀ z, 0 < z → HasDerivAt Ψ (ψ z) z) ∧ (∀ y z, 0 < y → y ≤ z → ψ y ≤ ψ z) ∧
    (∀ z, 0 < z → 0 ≤ ψ z) ∧ (∀ z, 0 < z → 0 ≤ Ψ z) ∧
    (∀ i ∈ N, ∀ z, 0 < z → z ≤ 1 → (R.al i - w) * z - (R.el i + σ + q * R.ga i) ≤ ψ z * z) ∧
    w + c + Ψ 1 ≤ W

/-- `s` bounds the gain per play of the vertex, over all admissible `(t, A, ρ)`. -/
def SB (R : Mult C) (ν x : ℝ) (i : C) (w s : ℝ) : Prop :=
  ∀ t A ρ, 0 ≤ t → t ≤ x → 0 ≤ A → A ≤ t → rlow t ≤ ρ → ρ ≤ 1 - A → R.K ν i t A ρ ≤ s + 2 * ρ * w

/-- The signs that the multipliers must have. -/
structure Mult.Ok (R : Mult C) (N : Set C) : Prop where
  w : 0 ≤ R.w
  n : 0 ≤ R.n
  al : ∀ i ∈ N, 0 ≤ R.al i
  el : ∀ i ∈ N, 0 ≤ R.el i
  ga : ∀ i ∈ N, 0 ≤ R.ga i

section Integrands

variable (m : ι → ℝ) (D H : ℝ → ι → ι → ℝ) (a : ι) (R : Mult C) (cl : ι → C) (j : ι)

/-- Gain from the plays of `aj`. -/
def pG (ν : ℝ) (lg : ι → ℝ) (p : ι × ι) (t : ℝ) : ℝ :=
  speed p a j * (R.K ν (cl j) (level m (D t) a) (dot m (D t a) (H t j)) (1 - S m (D t) (H t) a j)
    + R.ga (cl j) * lg j)

/-- Gain from the own hits on `j`. -/
def jG (p : ι × ι) (t : ℝ) : ℝ :=
  part m p a fun l ↦ 2 * D t l j * (R.al (cl l) * H t a j - R.el (cl l))

/-- The coefficient of `-q_j`. -/
def gG (p : ι × ι) (t : ℝ) : ℝ := part m p a fun l ↦ 2 * D t l j * R.ga (cl l)

/-- Own forced closings. -/
def cG (p : ι × ι) (t : ℝ) : ℝ := part m p a (fun l ↦ 2 * D t l j) * H t a j

/-- Free closings. -/
def rG (p : ι × ι) (t : ℝ) : ℝ := speed p a j * (2 * (1 - S m (D t) (H t) a j))

/-- All own hits. -/
def uG (p : ι × ι) (t : ℝ) : ℝ := part m p a fun l ↦ 2 * D t l j

end Integrands

namespace Core

variable {m : ι → ℝ} {T : ℝ} {plan : ℝ → ι × ι} {D H : ℝ → ι → ι → ℝ}

theorem exists_all (h : Core m T plan D H) (a : ι) (R : Mult C) (cl : ι → C) (ν : ℝ) (lg : ι → ℝ)
    (j : ι) :
    (∃ P, IsAcc m T plan D H (pG m D H a R cl j ν lg) P) ∧
    (∃ J, IsAcc m T plan D H (jG m D H a R cl j) J) ∧
    (∃ G, IsAcc m T plan D H (gG m D a R cl j) G) ∧
    (∃ c, IsAcc m T plan D H (cG m D H a j) c) ∧
    (∃ r, IsAcc m T plan D H (rG m D H a j) r) ∧
    (∃ U, IsAcc m T plan D H (uG m D a j) U) := by
  have c1 := fun k l ↦ h.D_cont k l
  have c2 := fun k l ↦ h.H_cont k l
  refine ⟨h.exists_isAcc _ fun p ↦ ?_, h.exists_isAcc _ fun p ↦ ?_, h.exists_isAcc _ fun p ↦ ?_,
    h.exists_isAcc _ fun p ↦ ?_, h.exists_isAcc _ fun p ↦ ?_, h.exists_isAcc _ fun p ↦ ?_⟩
  · have c3 := h.level_cont a
    have c4 := h.dot_cont (c1 a) (c2 j)
    have c5 := h.S_cont a j
    unfold pG Mult.K
    fun_prop
  · exact h.part_cont p a fun l ↦ by have := c1 l j; have := c2 a j; fun_prop
  · exact h.part_cont p a fun l ↦ by have := c1 l j; fun_prop
  · exact (h.part_cont p a fun l ↦ by have := c1 l j; fun_prop).mul (c2 a j)
  · have c5 := h.S_cont a j
    unfold rG
    fun_prop
  · exact h.part_cont p a fun l ↦ by have := c1 l j; fun_prop

theorem gG_nonneg (h : Core m T plan D H) (a : ι) {R : Mult C} {N : Set C} (hR : R.Ok N) {cl : ι → C}
    (hcl : ∀ l, cl l ∈ N) (j : ι) {G : ℝ → ℝ} (hG : IsAcc m T plan D H (gG m D a R cl j) G)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ G t := by
  have := h.mono le_rfl ht.1 ht.2 hG.2.1 fun v _ hv g ↦ ⟨_, hG.2.2 v hv g,
    h.part_nonneg _ a fun l _ ↦ mul_nonneg
      (mul_nonneg zero_le_two (h.D_nonneg ⟨hv.1.le, hv.2.le⟩ l j)) (hR.ga _ (hcl l))⟩
  rwa [hG.1] at this

/-- Gain per play of the vertex. -/
theorem static_P (h : Core m T plan D H) (hH : Hyp m T D H) (a : ι) {R : Mult C} {cl : ι → C}
    {ν x : ℝ} {lg : ι → ℝ} (j : ι) {P r : ℝ → ℝ} (hP : IsAcc m T plan D H (pG m D H a R cl j ν lg) P)
    (hr : IsAcc m T plan D H (rG m D H a j) r) (hx : level m (D T) a ≤ x)
    {w s : ℝ} (hs : SB R ν x (cl j) w s) :
    P T ≤ (s + R.ga (cl j) * lg j) * D T a j + w * r T := by
  have := h.mono (F := fun t ↦ (s + R.ga (cl j) * lg j) * D t a j + w * r t - P t) le_rfl
    h.T_nonneg le_rfl
    (((continuousOn_const.mul (h.D_cont a j)).add (continuousOn_const.mul hr.2.1)).sub hP.2.1)
    fun v _ hv g ↦ by
      refine ⟨_, (((g.2.2.1 a j).const_mul _).fun_add ((hr.2.2 v hv g).const_mul w)).fun_sub
        (hP.2.2 v hv g), ?_⟩
      have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
      have h1 := hs (level m (D v) a) (dot m (D v a) (H v j)) (1 - S m (D v) (H v) a j)
        (h.level_nonneg hv' a) ((h.level_mono hv'.1 hv'.2 le_rfl a).trans hx) (h.A_nonneg hv' a j)
        (h.A_le hv' a j) (h.rho_ge hH hv' a j) (by
          rw [S_eq]
          have := h.A_nonneg hv' j a
          linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (speed_nonneg (plan v) a j)
      simp only [rG, pG]
      linarith
  simp only [hP.1, hr.1, h.D_zero] at this
  linarith

/-- The height bound: what is still open, plus the free closings, plus the own forced closings, is
at most `1`. -/
theorem static_H (h : Core m T plan D H) (a j : ι) {c r : ℝ → ℝ}
    (hc : IsAcc m T plan D H (cG m D H a j) c) (hr : IsAcc m T plan D H (rG m D H a j) r)
    {t : ℝ} (ht : t ∈ Icc 0 T) : H t a j + r t ≤ 1 - c t := by
  have := h.mono (F := fun t ↦ 1 - c t - H t a j - r t) le_rfl ht.1 ht.2
    (((continuousOn_const.sub hc.2.1).sub (h.H_cont a j)).sub hr.2.1)
    fun v _ hv g ↦ by
      refine ⟨_, (((hc.2.2 v hv g).const_sub 1).fun_sub (g.2.2.2 a j)).fun_sub (hr.2.2 v hv g), ?_⟩
      have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
      have h1 := h.H_deriv_le hv' (plan v) a j
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (1 - S m (D v) (H v) a j) 0)
        (speed_nonneg (plan v) a j)
      simp only [cG, rG, part_const_mul]
      linarith
  simp only [hc.1, hr.1, h.H_zero] at this
  linarith

theorem r_nonneg (h : Core m T plan D H) (hH : Hyp m T D H) (a j : ι) {r : ℝ → ℝ}
    (hr : IsAcc m T plan D H (rG m D H a j) r) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ r t := by
  have := h.mono le_rfl ht.1 ht.2 hr.2.1 fun v _ hv g ↦ ⟨_, hr.2.2 v hv g, by
    have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
    have h1 := (h.rlow_level_nonneg hv' a).trans (h.rho_ge hH hv' a j)
    exact mul_nonneg (speed_nonneg _ _ _) (by linarith)⟩
  rwa [hr.1] at this

theorem static_pos (h : Core m T plan D H) (hH : Hyp m T D H) (a j : ι) {c r U : ℝ → ℝ}
    (hc : IsAcc m T plan D H (cG m D H a j) c) (hr : IsAcc m T plan D H (rG m D H a j) r)
    (hU : IsAcc m T plan D H (uG m D a j) U) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < 1 - c t := by
  have := h.mono (F := fun t ↦ (1 - c t) * Real.exp (U t)) le_rfl ht.1 ht.2
    ((continuousOn_const.sub hc.2.1).mul hU.2.1.rexp)
    fun v _ hv g ↦ by
      refine ⟨_, ((hc.2.2 v hv g).const_sub 1).fun_mul (hU.2.2 v hv g).exp, ?_⟩
      have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
      have h1 := h.static_H a j hc hr hv'
      have h2 := h.r_nonneg hH a j hr hv'
      have h3 : 0 ≤ uG m D a j (plan v) v :=
        h.part_nonneg _ a fun l _ ↦ mul_nonneg zero_le_two (h.D_nonneg hv' l j)
      have h4 : cG m D H a j (plan v) v = uG m D a j (plan v) v * H v a j := rfl
      have h5 := mul_nonneg (mul_nonneg h3 (by linarith : 0 ≤ 1 - c v - H v a j))
        (Real.exp_pos (U v)).le
      rw [h4]
      linarith
  simp only [hc.1, hU.1, Real.exp_zero] at this
  have h1 := Real.exp_pos (U t)
  by_contra h2
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h2) h1.le
  linarith

/-- Gain from the own hits. -/
theorem static_J (h : Core m T plan D H) (hH : Hyp m T D H) (a j : ι) {R : Mult C} {N : Set C}
    (hR : R.Ok N) {cl : ι → C} (hcl : ∀ l, cl l ∈ N) {L κ : ℝ} (hL : 0 ≤ L)
    {J G c r U uT uN : ℝ → ℝ}
    (hJ : IsAcc m T plan D H (jG m D H a R cl j) J) (hG : IsAcc m T plan D H (gG m D a R cl j) G)
    (hc : IsAcc m T plan D H (cG m D H a j) c) (hr : IsAcc m T plan D H (rG m D H a j) r)
    (hU : IsAcc m T plan D H (uG m D a j) U)
    (huT : IsAcc m T plan D H (uTG m D a L j) uT) (huN : IsAcc m T plan D H (uNG m D a L j) uN)
    {w q W : ℝ} (hq : 0 ≤ q) (hW : WB R κ N w q W) :
    w * (1 - c T) + J T - q * G T - κ / 2 * R.w * uT T ^ 2 - R.n * uN T ≤ W := by
  obtain ⟨σ, d, Ψ, ψ, hσ, hσn, hd, hΨ, hmono, hψ, hΨ0, hline, hW⟩ := hW
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  have key := h.mono (F := fun t ↦ q * G t + σ * (uT t + uN t) - w * (1 - c t) - J t - Ψ (1 - c t))
    le_rfl h.T_nonneg le_rfl
    ((((continuousOn_const.mul hG.2.1).add (continuousOn_const.mul (huT.2.1.add huN.2.1))).sub
      (continuousOn_const.mul (continuousOn_const.sub hc.2.1))).sub hJ.2.1 |>.sub (by
        intro t ht
        have h1 := (hΨ _ (h.static_pos hH a j hc hr hU ht)).continuousAt
        exact ContinuousAt.comp_continuousWithinAt (f := fun t ↦ 1 - c t) h1
          ((continuousOn_const.sub hc.2.1) t ht)))
    fun v _ hv g ↦ by
      have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
      have hpos := h.static_pos hH a j hc hr hU hv'
      have dc := (hc.2.2 v hv g).const_sub 1
      refine ⟨_, ((((hG.2.2 v hv g).const_mul q).fun_add
        (((huT.2.2 v hv g).fun_add (huN.2.2 v hv g)).const_mul σ)).fun_sub (dc.const_mul w)).fun_sub
        (hJ.2.2 v hv g) |>.fun_sub ((hΨ _ hpos).comp v dc), ?_⟩
      have e1 : uTG m D a L j (plan v) v + uNG m D a L j (plan v) v
          = part m (plan v) a fun l ↦ 2 * D v l j := by
        rw [uTG, uNG, ← part_add]
        congr 1
        ext l
        rcases le_total (D v l j) L with h1 | h1
        · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
      have e2 : q * gG m D a R cl j (plan v) v
            + σ * (uTG m D a L j (plan v) v + uNG m D a L j (plan v) v)
            - w * -(cG m D H a j (plan v) v) - jG m D H a R cl j (plan v) v
            - ψ (1 - c v) * -(cG m D H a j (plan v) v)
          = part m (plan v) a fun l ↦ 2 * D v l j * (ψ (1 - c v) * H v a j
            - ((R.al (cl l) - w) * H v a j - (R.el (cl l) + σ + q * R.ga (cl l)))) := by
        rw [e1, gG, cG, jG]
        simp only [part, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [e2]
      refine h.part_nonneg _ a fun l _ ↦
        mul_nonneg (mul_nonneg zero_le_two (h.D_nonneg hv' l j)) ?_
      rcases (h.H_nonneg hv' a j).eq_or_lt with h0 | h0
      · rw [← h0]
        have := hR.el _ (hcl l)
        have := mul_nonneg hq (hR.ga _ (hcl l))
        linarith
      · have h1 := hline _ (hcl l) _ h0 (h.H_le_one hv' a j)
        have h2 := h.static_H a j hc hr hv'
        have h3 := h.r_nonneg hH a j hr hv'
        have h4 := mul_le_mul_of_nonneg_right (hmono _ (1 - c v) h0 (by linarith)) h0.le
        linarith
  simp only [hG.1, huT.1, huN.1, hc.1, hJ.1] at key
  have h1 := hΨ0 _ (h.static_pos hH a j hc hr hU hT)
  have h2 := hd _ (h.uT_nonneg hL huT hT)
  have h3 := mul_le_mul_of_nonneg_right hσn (h.uN_nonneg huN hT)
  simp only [sub_zero] at key
  linarith

/-- The dual inequality (Lemma "dual" of the paper) for the row `a`. -/
theorem dual_sum (h : Core m T plan D H) (hH : Hyp m T D H) (a : ι) {R : Mult C} {N : Set C}
    (hR : R.Ok N) {cl : ι → C} (hcl : ∀ l, cl l ∈ N) {r₁ ν κ L : ℝ} (hr₁ : 0 < r₁)
    (hν : Nfun r₁ 1 ≤ ν) (hκ0 : 0 ≤ κ) (hκ : κ ≤ r₁ * (1 - Real.exp (-(1 / r₁))))
    (hL : L = 1 / (2 * r₁)) {q lg : ι → ℝ}
    (hcoup : ∀ l, ∀ t ∈ Icc 0 T,
      R.ga (cl l) * (2 * dot m (D t l) q) ≤ R.ga (cl l) * lg l)
    {P J G uT uN : ι → ℝ → ℝ}
    (hP : ∀ j, IsAcc m T plan D H (pG m D H a R cl j ν lg) (P j))
    (hJ : ∀ j, IsAcc m T plan D H (jG m D H a R cl j) (J j))
    (hG : ∀ j, IsAcc m T plan D H (gG m D a R cl j) (G j))
    (huT : ∀ j, IsAcc m T plan D H (uTG m D a L j) (uT j))
    (huN : ∀ j, IsAcc m T plan D H (uNG m D a L j) (uN j)) :
    0 ≤ ∑ j, m j * (P j T + J j T - κ / 2 * R.w * uT j T ^ 2 - R.n * uN j T - q j * G j T)
      + (R.e * level m (D T) a + R.s * level m (D T) a ^ 2 / 2) := by
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  obtain ⟨I, hI⟩ := h.exists_pay a
  have hc : ContinuousOn (fun t ↦ ∑ j, m j * (P j t + J j t - q j * G j t)
      + (R.e * level m (D t) a + R.s * level m (D t) a ^ 2 / 2)
      - 2 * R.w * I t - 2 * ν * R.n * level m (D t) a) (Icc 0 T) := by
    have c1 := h.level_cont a
    have c2 := hI.2.1
    have c3 : ContinuousOn (fun t ↦ ∑ j, m j * (P j t + J j t - q j * G j t)) (Icc 0 T) :=
      continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
        (((hP j).2.1.add (hJ j).2.1).sub (continuousOn_const.mul (hG j).2.1))
    fun_prop
  have key := h.mono le_rfl h.T_nonneg le_rfl hc fun v _ hv g ↦ by
    have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le⟩
    have d1 : ∀ j ∈ Finset.univ, HasDerivAt (fun t ↦ m j * (P j t + J j t - q j * G j t))
        (m j * (pG m D H a R cl j ν lg (plan v) v + jG m D H a R cl j (plan v) v
          - q j * gG m D a R cl j (plan v) v)) v := fun j _ ↦
      ((((hP j).2.2 v hv g).fun_add ((hJ j).2.2 v hv g)).fun_sub
        (((hG j).2.2 v hv g).const_mul (q j))).const_mul (m j)
    have d2 := h.level_deriv g a
    refine ⟨_, (((HasDerivAt.fun_sum d1).fun_add ((d2.const_mul R.e).fun_add
      (((d2.fun_pow 2).const_mul R.s).div_const 2))).fun_sub ((hI.2.2 v hv g).const_mul
      (2 * R.w))).fun_sub (d2.const_mul (2 * ν * R.n)), ?_⟩
    have e1 : ∑ j, m j * pG m D H a R cl j ν lg (plan v) v
        = part m (plan v) a fun l ↦ R.K ν (cl l) (level m (D v) a) (dot m (D v a) (H v l))
          (1 - S m (D v) (H v) a l) + R.ga (cl l) * lg l := rfl
    have e2 : ∑ j, m j * jG m D H a R cl j (plan v) v
        = part m (plan v) a fun l ↦ 2 * R.al (cl l) * dot m (D v l) (H v a)
          - 2 * R.el (cl l) * level m (D v) l := by
      have h1 := sum_part m (plan v) a
        (fun l j ↦ 2 * D v l j * (R.al (cl l) * H v a j - R.el (cl l))) fun _ ↦ 1
      simp only [mul_one] at h1
      simp only [jG]
      rw [h1]
      congr 1
      ext l
      simp only [dot, level, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have e3 : ∑ j, m j * (q j * gG m D a R cl j (plan v) v)
        = part m (plan v) a fun l ↦ R.ga (cl l) * (2 * dot m (D v l) q) := by
      have h1 := sum_part m (plan v) a (fun l j ↦ 2 * D v l j * R.ga (cl l)) q
      have h2 : ∑ j, m j * (q j * gG m D a R cl j (plan v) v) =
          ∑ j, m j * (part m (plan v) a (fun l ↦ 2 * D v l j * R.ga (cl l)) * q j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [gG]; ring
      rw [h2, h1]
      congr 1
      ext l
      simp only [dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have e4 : ∑ j, m j * (pG m D H a R cl j ν lg (plan v) v + jG m D H a R cl j (plan v) v
          - q j * gG m D a R cl j (plan v) v)
        = part m (plan v) a (fun l ↦ (R.K ν (cl l) (level m (D v) a) (dot m (D v a) (H v l))
          (1 - S m (D v) (H v) a l) + R.ga (cl l) * lg l) + (2 * R.al (cl l) * dot m (D v l) (H v a)
          - 2 * R.el (cl l) * level m (D v) l) + -1 * (R.ga (cl l) * (2 * dot m (D v l) q))) := by
      rw [part_add, part_add, part_const_mul, ← e1, ← e2, ← e3]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have e5 : R.e * lspeed m (plan v) a + R.s * ((2:ℕ) * level m (D v) a ^ (2 - 1)
          * lspeed m (plan v) a) / 2 - 2 * ν * R.n * lspeed m (plan v) a
        = part m (plan v) a fun _ ↦ R.e + R.s * level m (D v) a - 2 * ν * R.n := by
      rw [part_const]; push_cast; ring
    have e6 := part_const_mul m (plan v) a (-(2 * R.w)) fun l ↦
      level m (D v) a - dot m (D v a) (H v l)
    have e7 : 0 ≤ part m (plan v) a (fun l ↦ ((R.K ν (cl l) (level m (D v) a)
          (dot m (D v a) (H v l))
          (1 - S m (D v) (H v) a l) + R.ga (cl l) * lg l) + (2 * R.al (cl l) * dot m (D v l) (H v a)
          - 2 * R.el (cl l) * level m (D v) l) + -1 * (R.ga (cl l) * (2 * dot m (D v l) q)))
          + (R.e + R.s * level m (D v) a - 2 * ν * R.n)
          + -(2 * R.w) * (level m (D v) a - dot m (D v a) (H v l))) := by
      refine h.part_nonneg _ a fun l _ ↦ ?_
      have h1 := hcoup l v hv'
      have h2 := mul_nonneg (hR.el _ (hcl l)) (sub_nonneg.2 (h.level_lt_one l hv').le)
      rw [Mult.K, S_eq]
      linarith
    rw [part_add, part_add, ← e4, ← e5, e6] at e7
    rw [payG]
    linarith
  simp only [(hP _).1, (hJ _).1, (hG _).1, h.level_zero, hI.1] at key
  simp only [mul_zero, sub_zero, add_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at key
  have h1 := mul_le_mul_of_nonneg_left (h.pay_ge hr₁ hκ0 hκ hL hI huT hT)
    (mul_nonneg zero_le_two hR.w)
  subst hL
  have h2 := mul_le_mul_of_nonneg_left (h.uN_sum_le hH hr₁ hν huN hT) hR.n
  have h3 : ∑ j, m j * (P j T + J j T - κ / 2 * R.w * uT j T ^ 2 - R.n * uN j T - q j * G j T)
      = ∑ j, m j * (P j T + J j T - q j * G j T)
        - 2 * R.w * (κ / 4 * ∑ j, m j * uT j T ^ 2) - R.n * ∑ j, m j * uN j T := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h3]
  linarith

/-- **Interface for one row.** -/
theorem row_bound (h : Core m T plan D H) (hH : Hyp m T D H) (a : ι) {R : Mult C} {N : Set C}
    (hR : R.Ok N) {cl : ι → C} (hcl : ∀ l, cl l ∈ N) {r₁ ν κ x : ℝ} (hr₁ : 0 < r₁)
    (hν : Nfun r₁ 1 ≤ ν) (hκ0 : 0 ≤ κ) (hκ : κ ≤ r₁ * (1 - Real.exp (-(1 / r₁))))
    (hx : level m (D T) a ≤ x) {q lg : ι → ℝ}
    (hcoup : ∀ l, ∀ t ∈ Icc 0 T, R.ga (cl l) * (2 * dot m (D t l) q) ≤ R.ga (cl l) * lg l) :
    ∃ V G : ι → ℝ, (∀ j, 0 ≤ G j) ∧
      0 ≤ ∑ j, m j * (V j - q j * G j)
        + (R.e * level m (D T) a + R.s * level m (D T) a ^ 2 / 2) ∧
      ∀ j w q' W s, 0 ≤ w → 0 ≤ q' → WB R κ N w q' W → SB R ν x (cl j) w s →
        V j - q' * G j ≤ W - w * H T a j + (s + R.ga (cl j) * lg j) * D T a j := by
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  have hL : 0 ≤ 1 / (2 * r₁) := by positivity
  have hall := h.exists_all a R cl ν lg
  choose P hP using fun j ↦ (hall j).1
  choose J hJ using fun j ↦ (hall j).2.1
  choose G hG using fun j ↦ (hall j).2.2.1
  choose c hc using fun j ↦ (hall j).2.2.2.1
  choose r hr using fun j ↦ (hall j).2.2.2.2.1
  choose U hU using fun j ↦ (hall j).2.2.2.2.2
  choose uT huT using fun j ↦ h.exists_uT a (1 / (2 * r₁)) j
  choose uN huN using fun j ↦ h.exists_uN a (1 / (2 * r₁)) j
  refine ⟨fun j ↦ P j T + J j T - κ / 2 * R.w * uT j T ^ 2 - R.n * uN j T, fun j ↦ G j T,
    fun j ↦ h.gG_nonneg a hR hcl j (hG j) hT,
    h.dual_sum hH a hR hcl hr₁ hν hκ0 hκ rfl hcoup hP hJ hG huT huN, ?_⟩
  intro j w q' W s hw hq' hW hs
  have h1 := h.static_P hH a j (hP j) (hr j) hx hs
  have h2 := h.static_J hH a j hR hcl hL (hJ j) (hG j) (hc j) (hr j) (hU j) (huT j) (huN j) hq' hW
  have h3 := mul_le_mul_of_nonneg_left (h.static_H a j (hc j) (hr j) hT) hw
  beta_reduce
  linarith

end Core

end TriangleGame.GroupModel
