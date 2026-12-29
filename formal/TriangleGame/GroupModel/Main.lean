module

public import TriangleGame.GroupModel.Cert.Tree

/-!
# The theorem of Part I

`AxisStatement` is the strict inequality for pairs close to the axis (`e_{ab} ≤ 1/256`); the
certificate `Cert.sq_all` gives the same for all other pairs. Here both are combined: a continuity
argument shows that the hypothesis (H) holds during the whole play, and a change of the units of
mass and time reduces every `β > 2` to `β = 2` with total mass `2 / β < 1`.
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology

set_option linter.unusedSectionVars false

/-- The bound of the theorem holds strictly for all pairs with `e_{ab} ≤ 1/256`, as long as (H)
holds. -/
def AxisStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ι → ℝ) (T : ℝ) (plan : ℝ → ι × ι)
    (D H : ℝ → ι → ι → ℝ), Core m T plan D H → Hyp m T D H → ∀ a b : ι,
    level m (D T) b ≤ level m (D T) a →
    edge (level m (D T) a) (level m (D T) b) ≤ 1 / 256 →
    S m (D T) (H T) a b < 1 - eta (edge (level m (D T) a) (level m (D T) b))

theorem edge_symm (x y : ℝ) : edge x y = edge y x := by
  rw [edge, edge, min_comm, max_comm x y]

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {T : ℝ} {plan : ℝ → ι × ι}
  {D H : ℝ → ι → ι → ℝ}

namespace Core

/-- As long as (H) holds, it holds strictly at the end. -/
theorem strict (hax : AxisStatement) (h : Core m T plan D H) (hH : Hyp m T D H) (a b : ι) :
    S m (D T) (H T) a b < 1 - eta (edge (level m (D T) a) (level m (D T) b)) := by
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  have key : ∀ a b, level m (D T) b ≤ level m (D T) a →
      S m (D T) (H T) a b < 1 - eta (edge (level m (D T) a) (level m (D T) b)) := fun a b hab ↦ by
    rcases le_or_gt (edge (level m (D T) a) (level m (D T) b)) (1 / 256) with he | he
    · exact hax ι m T plan D H h hH a b hab he
    · have ha := h.level_nonneg hT a
      have hb := h.level_nonneg hT b
      have ha1 := h.level_lt_one a hT
      exact Cert.sq_all ι m T plan D H h hH a b (by simpa using ha) (by norm_num; exact ha1)
        (by simpa using hb) (by norm_num; linarith) hab he
  rcases le_total (level m (D T) b) (level m (D T) a) with hab | hab
  · exact key a b hab
  · rw [S_symm, edge_symm]
    exact key b a hab

/-- The first part of a play is a play. -/
theorem restrict (h : Core m T plan D H) {t : ℝ} (ht : t ∈ Icc 0 T) : Core m t plan D H where
  D_zero := h.D_zero
  H_zero := h.H_zero
  D_cont k l := (h.D_cont k l).mono (Icc_subset_Icc_right ht.2)
  H_cont k l := (h.H_cont k l).mono (Icc_subset_Icc_right ht.2)
  rules := by
    obtain ⟨B, hB, hr⟩ := h.rules
    exact ⟨B, hB, fun u hu ↦ hr u ⟨hu.1, hu.2.trans_le ht.2⟩⟩
  T_nonneg := ht.1
  m_pos := h.m_pos
  m_sum := h.m_sum

theorem eta_edge_cont (h : Core m T plan D H) (a b : ι) :
    ContinuousOn (fun t ↦ eta (edge (level m (D t) a) (level m (D t) b))) (Icc 0 T) := by
  have ha := h.level_cont a
  have hb := h.level_cont b
  unfold edge
  fun_prop

/-- The hypothesis (H) holds during the whole play. -/
theorem hyp (hax : AxisStatement) (h : Core m T plan D H) : Hyp m T D H := by
  have hg : ∀ a b, ContinuousOn (fun t ↦ 1 - S m (D t) (H t) a b) (Icc 0 T) := fun a b ↦
    continuousOn_const.sub (h.S_cont a b)
  -- `A` is the set of the times up to which (H) holds
  let A : Set ℝ := {t | Hyp m t D H}
  have hA : IsClosed (A ∩ Icc 0 T) := by
    refine isClosed_of_closure_subset fun t ht ↦ ?_
    have ht' : t ∈ Icc 0 T := closure_minimal inter_subset_right isClosed_Icc ht
    refine ⟨fun s hs k l ↦ ?_, ht'⟩
    rcases hs.2.eq_or_lt with rfl | hst
    · have hQ := isClosed_Icc.isClosed_le (h.eta_edge_cont k l) (hg k l)
      have hAQ : A ∩ Icc 0 T ⊆ {u ∈ Icc 0 T | eta (edge (level m (D u) k) (level m (D u) l))
          ≤ 1 - S m (D u) (H u) k l} := fun u hu ↦ ⟨hu.2, hu.1 u ⟨hu.2.1, le_rfl⟩ k l⟩
      exact (closure_minimal hAQ hQ ht).2
    · obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 ht (Ioi s) isOpen_Ioi hst
      exact hu'.1 s ⟨hs.1, le_of_lt hu⟩ k l
  have h0 : (0:ℝ) ∈ A := fun s hs k l ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    have : S m (D 0) (H 0) k l = 0 := by simp [S, h.D_zero]
    rw [this]
    exact (eta_le _).trans (by norm_num)
  refine hA.Icc_subset_of_forall_mem_nhdsWithin h0 (fun t ht ↦ ?_) ⟨h.T_nonneg, le_rfl⟩
  have ht' : t ∈ Icc 0 T := ⟨ht.2.1, ht.2.2.le⟩
  have h1 : ∀ᶠ s in 𝓝[Icc 0 T] t, ∀ k l,
      eta (edge (level m (D s) k) (level m (D s) l)) < 1 - S m (D s) (H s) k l :=
    eventually_all.2 fun k ↦ eventually_all.2 fun l ↦
      (h.eta_edge_cont k l t ht').eventually_lt (hg k l t ht')
        (by linarith [(h.restrict ht').strict hax ht.1 k l])
  have h2 : ∀ᶠ s in 𝓝[≥] t, ∀ k l,
      eta (edge (level m (D s) k) (level m (D s) l)) < 1 - S m (D s) (H s) k l :=
    h1.filter_mono (nhdsWithin_le_iff.2 (Icc_mem_nhdsGE_of_mem ht.2))
  obtain ⟨u, hu, h3⟩ := (mem_nhdsGE_iff_exists_Ico_subset' ht.2.2).1 h2
  filter_upwards [Ioo_mem_nhdsGT hu] with y hy s hs k l
  rcases le_or_gt s t with hst | hst
  · exact ht.1 s ⟨hs.1, hst⟩ k l
  · exact (h3 ⟨hst.le, hs.2.trans_lt hy.2⟩ k l).le

end Core

/-! ### The change of units -/

variable {c : ℝ}

theorem level_scale (hc : c ≠ 0) (m : ι → ℝ) (D : ι → ι → ℝ) (a : ι) :
    level (fun k ↦ c * m k) (fun k l ↦ D k l / c) a = level m D a :=
  Finset.sum_congr rfl fun k _ ↦ by field_simp

theorem S_scale (hc : c ≠ 0) (m : ι → ℝ) (D H : ι → ι → ℝ) (a b : ι) :
    S (fun k ↦ c * m k) (fun k l ↦ D k l / c) H a b = S m D H a b :=
  Finset.sum_congr rfl fun k _ ↦ by field_simp

theorem sqSpeed_scale (hc : c ≠ 0) (m : ι → ℝ) (D : ι → ι → ℝ) (p : ι × ι) (k l : ι) :
    sqSpeed (fun k ↦ c * m k) (fun k l ↦ D k l / c) p k l = sqSpeed m D p k l :=
  Finset.sum_congr rfl fun j _ ↦ by field_simp

/-- A play with the parameter `β > 2` and total mass `1` becomes a play with `β = 2` and total mass
`c = 2 / β`, when masses are multiplied by `c`, and times and densities are divided by `c`. -/
theorem IsPlay.core {β : ℝ} (hβ : 2 < β) (hm : ∀ k, 0 < m k) (hm1 : ∑ k, m k = 1) (hT : 0 ≤ T)
    (h : IsPlay β m T plan D H) (hc : c = 2 / β) :
    Core (fun k ↦ c * m k) (T / c) (fun t ↦ plan (c * t)) (fun t k l ↦ D (c * t) k l / c)
      (fun t ↦ H (c * t)) := by
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcβ : c * β = 2 := by rw [hc]; field_simp
  have hmaps : MapsTo (fun t ↦ c * t) (Icc 0 (T / c)) (Icc 0 T) := fun t ht ↦
    ⟨mul_nonneg hc0.le ht.1, by have := (le_div_iff₀ hc0).1 ht.2; linarith⟩
  have hcont : Continuous fun t : ℝ ↦ c * t := by fun_prop
  refine
    { D_zero := fun k l ↦ by simp [h.D_zero]
      H_zero := fun k l ↦ by simp [h.H_zero]
      D_cont := fun k l ↦ ((h.D_cont k l).comp hcont.continuousOn hmaps).div_const c
      H_cont := fun k l ↦ (h.H_cont k l).comp hcont.continuousOn hmaps
      rules := ?_
      T_nonneg := by positivity
      m_pos := fun k ↦ mul_pos hc0 (hm k)
      m_sum := by
        rw [← Finset.mul_sum, hm1, hc, mul_one, div_lt_one (by linarith)]
        exact hβ }
  obtain ⟨B, hB, hr⟩ := h.rules
  refine ⟨(fun t ↦ c * t) ⁻¹' B, hB.preimage (mul_right_injective₀ hc0.ne').injOn,
    fun t ht htB ↦ ?_⟩
  have ht' : c * t ∈ Ioo 0 T :=
    ⟨mul_pos hc0 ht.1, by have := (lt_div_iff₀ hc0).1 ht.2; linarith⟩
  obtain ⟨r1, r2, r3, r4⟩ := hr (c * t) ht' htB
  have hd : HasDerivAt (fun t ↦ c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
  refine ⟨hcont.continuousAt.eventually r1, r2, fun k l ↦ ?_, fun k l ↦ ?_⟩
  · have := ((r3 k l).comp t hd).div_const c
    rwa [mul_div_cancel_right₀ _ hc0.ne'] at this
  · have := (r4 k l).comp t hd
    refine this.congr_deriv ?_
    rw [sqSpeed_scale hc0.ne', S_scale hc0.ne', ← hcβ]
    ring

end

/-- **The theorem of Part I**, from the statement for the pairs near the axis. -/
theorem pairRule_of_axis (hax : AxisStatement) : PairRuleTheorem := by
  intro β hβ ι _ _ m T plan D H hm hm1 h t ht a b
  obtain ⟨c, hc⟩ : ∃ c, c = 2 / β := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c < 1 := by rw [hc, div_lt_one (by linarith)]; exact hβ
  have hC := IsPlay.core hβ hm hm1 (ht.1.trans ht.2) h hc
  have ht' : t / c ∈ Icc 0 (T / c) :=
    ⟨div_nonneg ht.1 hc0.le, div_le_div_of_nonneg_right ht.2 hc0.le⟩
  have hct : c * (t / c) = t := mul_div_cancel₀ t hc0.ne'
  have h1 := hC.hyp hax (t / c) ht' a b
  have h2 := hC.level_le a ht'
  have h3 := hC.level_le b ht'
  simp only [level_scale hc0.ne', S_scale hc0.ne', hct, ← Finset.mul_sum, hm1, mul_one] at h1 h2 h3
  rw [← hc]
  refine ⟨h1, eta_mono (le_trans ?_ (le_max_right _ _)), eta_pos (Real.sqrt_pos.2 (by linarith))⟩
  rcases max_choice (level m (D t) a) (level m (D t) b) with h4 | h4 <;> rw [h4]
  · exact h2
  · exact h3

end TriangleGame.GroupModel
