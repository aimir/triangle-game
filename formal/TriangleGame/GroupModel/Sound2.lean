module

public import TriangleGame.GroupModel.Sound1

/-!
# Soundness of the checker, second part: the bound `W`
-/

@[expose] public section

namespace TriangleGame.GroupModel.Chk

open Set Filter Topology

/-- The unit of the checker. -/
local notation "U" => (1000000000000 : ℝ)

/-- `∫_0^z (a - b / y)⁺ dy`. -/
noncomputable def Psi (a b z : ℝ) : ℝ :=
  if a * z ≤ b then 0 else a * z - b - b * Real.log (a * z / b)

theorem Psi_nonneg {a b z : ℝ} (hb : 0 ≤ b) : 0 ≤ Psi a b z := by
  unfold Psi
  split_ifs with h
  · exact le_rfl
  · have h := not_le.1 h
    rcases hb.eq_or_lt with rfl | hb
    · simp only [zero_mul]; linarith
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (hb.trans h) hb)
      have h2 := mul_le_mul_of_nonneg_left h1 hb.le
      have h3 : b * (a * z / b - 1) = a * z - b := by field_simp
      linarith

theorem Psi_deriv {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) :
    HasDerivAt (Psi a b) (max (a - b / z) 0) z := by
  -- the formula for large `z`
  have hF : 0 < a → HasDerivAt (fun z ↦ a * z - b - b * Real.log (a * z / b)) (a - b / z) z := by
    intro ha
    rcases hb.eq_or_lt with rfl | hb
    · simpa using (hasDerivAt_id z).const_mul a
    · have h1 : HasDerivAt (fun z ↦ a * z / b) (a / b) z := by
        simpa using ((hasDerivAt_id z).const_mul a).div_const b
      have h2 := h1.log (by positivity)
      have h3 := ((((hasDerivAt_id z).const_mul a).sub_const b).sub (h2.const_mul b))
      refine h3.congr_deriv ?_
      field_simp
  rcases lt_trichotomy (a * z) b with h | h | h
  · have h1 : a - b / z ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hz]; exact h.le
    rw [max_eq_right h1]
    refine (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y in 𝓝 z, a * y < b := (continuous_const.mul continuous_id).continuousAt.eventually_lt
      continuousAt_const h
    filter_upwards [h2] with y hy
    simp [Psi, hy.le]
  · have h1 : a - b / z = 0 := by rw [← h]; field_simp; ring
    rw [h1, max_self]
    rcases ha.eq_or_lt with rfl | ha
    · have h2 : b = 0 := by rw [← h]; ring
      subst h2
      refine (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
      simp [Psi]
    · have h2 := hF ha
      rw [h1] at h2
      have h3 : a * z - b - b * Real.log (a * z / b) = 0 := by
        rcases hb.eq_or_lt with rfl | hb
        · simp [h]
        · rw [h, div_self hb.ne']; simp
      have h4 : Psi a b z = 0 := by simp [Psi, h]
      rw [hasDerivAt_iff_isLittleO] at h2 ⊢
      refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_of_le _ fun y ↦ ?_) h2
      rw [h3, h4]
      simp only [Psi, smul_zero, sub_zero]
      split_ifs
      · simp
      · exact le_rfl
  · have ha : 0 < a := by
      rcases ha.eq_or_lt with rfl | ha
      · simp only [zero_mul] at h; linarith
      · exact ha
    have h1 : 0 ≤ a - b / z := by
      rw [sub_nonneg, div_le_iff₀ hz]; exact h.le
    rw [max_eq_left h1]
    refine (hF ha).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y in 𝓝 z, b < a * y := continuousAt_const.eventually_lt
      (continuous_const.mul continuous_id).continuousAt h
    filter_upwards [h2] with y hy
    simp [Psi, not_le.2 hy]

/-- Soundness of `ent`. -/
theorem le_ent (a b : ℕ) : U * Psi ((a : ℝ) / U) ((b : ℝ) / U) 1 ≤ ent a b := by
  unfold ent Psi
  rcases le_or_gt a b with h | h
  · have h1 : (a : ℝ) / U * 1 ≤ (b : ℝ) / U := by
      rw [mul_one]; gcongr
    rw [ite_eq_left h1, mul_zero]
    exact Nat.cast_nonneg _
  · have h1 : ¬ (a : ℝ) / U * 1 ≤ (b : ℝ) / U := by
      rw [mul_one, not_le]; gcongr
    rw [ite_eq_right h1]
    have h2 : Nat.ble a b = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    rw [h2, Bool.cond_false]
    have h3 : (Nat.sub a b : ℝ) = a - b := by
      have := Nat.cast_sub (R := ℝ) h.le
      exact this
    have h4 := natDiv_le (Nat.mul b (lnl a b)) 1000000000000
    have h5 : ((Nat.mul b (lnl a b) : ℕ) : ℝ) = b * lnl a b := by simp
    rw [h5] at h4
    have h6 : ((Nat.sub (Nat.sub a b) (Nat.div (Nat.mul b (lnl a b)) 1000000000000) : ℕ) : ℝ)
        ≥ (Nat.sub a b : ℕ) - (Nat.div (Nat.mul b (lnl a b)) 1000000000000 : ℕ) :=
      Nat.sub_le_iff_le_add.1 le_rfl |> fun h ↦ by
        have : Nat.sub a b ≤ Nat.sub (Nat.sub a b) (Nat.div (Nat.mul b (lnl a b)) 1000000000000)
          + Nat.div (Nat.mul b (lnl a b)) 1000000000000 := h
        have : ((Nat.sub a b : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 this
        push_cast at this ⊢
        linarith
    refine le_trans ?_ h6
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have : (Nat.div (Nat.mul 0 (lnl a 0)) 1000000000000 : ℕ) = 0 := by
        have h7 : Nat.mul 0 (lnl a 0) = 0 := Nat.zero_mul _
        rw [h7]
      rw [this, h3]
      refine le_of_eq ?_
      push_cast
      field_simp
      ring
    · have h7 := lnl_le hb h.le
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb
      have h8 : (a : ℝ) / U * 1 / (b / U) = a / b := by field_simp
      rw [h8, h3]
      have h9 := mul_le_mul_of_nonneg_left h7 hbR.le
      have h10 : (b : ℝ) * lnl a b / ((1000000000000 : ℕ) : ℝ) ≤ b * Real.log (a / b) := by
        rw [div_le_iff₀ (by norm_num)]; push_cast; linarith
      have h11 : U * (a / U * 1 - b / U - b / U * Real.log (a / b))
          = a - b - b * Real.log (a / b) := by field_simp
      rw [h11]
      linarith

/-! ### Chains of lines -/

@[simp] theorem Stk.ta_nil : Stk.nil.ta = 0 := rfl
@[simp] theorem Stk.tb_nil : Stk.nil.tb = 0 := rfl
@[simp] theorem Stk.ta_cons (a b t) : (Stk.cons a b t).ta = a := rfl
@[simp] theorem Stk.tb_cons (a b t) : (Stk.cons a b t).tb = b := rfl

/-- `ψ` of a chain. -/
noncomputable def psiS (z : ℝ) : Stk → ℝ
  | .nil => 0
  | .cons a b t => max (((a - t.ta : ℕ) : ℝ) / U - ((b - t.tb : ℕ) : ℝ) / U / z) 0 + psiS z t

/-- `Ψ` of a chain. -/
noncomputable def PsiS (z : ℝ) : Stk → ℝ
  | .nil => 0
  | .cons a b t => Psi (((a - t.ta : ℕ) : ℝ) / U) (((b - t.tb : ℕ) : ℝ) / U) z + PsiS z t

theorem psiS_nonneg (z : ℝ) (s : Stk) : 0 ≤ psiS z s := by
  induction s with
  | nil => exact le_rfl
  | cons a b t ih => exact add_nonneg (le_max_right _ _) ih

theorem PsiS_nonneg (z : ℝ) (s : Stk) : 0 ≤ PsiS z s := by
  induction s with
  | nil => exact le_rfl
  | cons a b t ih => exact add_nonneg (Psi_nonneg (by positivity)) ih

theorem psiS_mono {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (s : Stk) : psiS y s ≤ psiS z s := by
  induction s with
  | nil => exact le_rfl
  | cons a b t ih =>
    refine add_le_add (max_le_max ?_ le_rfl) ih
    have : ((b - t.tb : ℕ) : ℝ) / U / z ≤ ((b - t.tb : ℕ) : ℝ) / U / y := by gcongr
    linarith

theorem PsiS_deriv {z : ℝ} (hz : 0 < z) (s : Stk) : HasDerivAt (fun z ↦ PsiS z s) (psiS z s) z := by
  induction s with
  | nil => exact hasDerivAt_const z (0:ℝ)
  | cons a b t ih => exact (Psi_deriv (by positivity) (by positivity) hz).fun_add ih

theorem PsiS_le_area (s : Stk) : U * PsiS 1 s ≤ area s := by
  induction s with
  | nil => simp [PsiS]
  | cons a b t ih =>
    have h1 : area (.cons a b t) = ent (a - t.ta) (b - t.tb) + area t := rfl
    have h2 := le_ent (a - t.ta) (b - t.tb)
    rw [h1, PsiS]
    push_cast at h2 ⊢
    linarith

/-- The first and second coefficients increase along the chain. -/
def Stk.Good : Stk → Prop
  | .nil => True
  | .cons a b t => t.ta ≤ a ∧ t.tb ≤ b ∧ t.Good

/-- The number `x` is at most `0` or at most the value `a - b / z` of a line of the chain. -/
def Dom (z x : ℝ) : Stk → Prop
  | .nil => x ≤ 0
  | .cons a b t => x ≤ a - b / z ∨ Dom z x t

theorem Dom.mono {z x y : ℝ} (hxy : x ≤ y) {s : Stk} (h : Dom z y s) : Dom z x s := by
  induction s with
  | nil => exact hxy.trans h
  | cons a b t ih => exact h.imp hxy.trans ih

theorem Dom.of_nonpos {z x : ℝ} (h : x ≤ 0) (s : Stk) : Dom z x s := by
  induction s with
  | nil => exact h
  | cons a b t ih => exact .inr ih

theorem Dom.top {z : ℝ} (s : Stk) : Dom z (s.ta - s.tb / z) s := by
  cases s with
  | nil => simp [Dom]
  | cons a b t => exact .inl le_rfl

theorem top_le_psiS {z : ℝ} {s : Stk} (hs : s.Good) :
    ((s.ta : ℝ) - s.tb / z) / U ≤ psiS z s := by
  induction s with
  | nil => simp [psiS]
  | cons a b t ih =>
    obtain ⟨h1, h2, h3⟩ := hs
    have h4 := ih h3
    have h5 := le_max_left (((a - t.ta : ℕ) : ℝ) / U - ((b - t.tb : ℕ) : ℝ) / U / z) 0
    rw [psiS]
    refine le_trans (le_of_eq ?_) (add_le_add h5 h4)
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    simp only [Stk.ta_cons, Stk.tb_cons]
    ring

theorem Dom.le_psiS {z x : ℝ} {s : Stk} (hs : s.Good) (h : Dom z x s) : x / U ≤ psiS z s := by
  induction s with
  | nil => exact div_nonpos_of_nonpos_of_nonneg h (by norm_num)
  | cons a b t ih =>
    rcases h with h | h
    · refine le_trans ?_ (top_le_psiS hs)
      simp only [Stk.ta_cons, Stk.tb_cons]
      gcongr
    · exact (ih hs.2.2 h).trans (le_add_of_nonneg_left (le_max_right _ _))

/-- A line between two others is superfluous. -/
theorem middle_line {a₀ b₀ a₁ b₁ a b : ℕ} {z : ℝ} (hz : 0 < z) (h0 : a₀ ≤ a₁) (h1 : a₁ ≤ a)
    (h2 : b₀ ≤ b₁) (h : (b - b₁) * (a₁ - a₀) ≤ (b₁ - b₀) * (a - a₁)) :
    (a₁ : ℝ) - b₁ / z ≤ a₀ - b₀ / z ∨ (a₁ : ℝ) - b₁ / z ≤ a - b / z := by
  have h0' : (a₀ : ℝ) ≤ a₁ := by exact_mod_cast h0
  have h1' : (a₁ : ℝ) ≤ a := by exact_mod_cast h1
  have h2' : (b₀ : ℝ) ≤ b₁ := by exact_mod_cast h2
  simp only [div_eq_mul_inv]
  have hu : 0 < z⁻¹ := inv_pos.2 hz
  rcases le_or_gt b b₁ with hb | hb
  · right
    have hb' : (b : ℝ) ≤ b₁ := by exact_mod_cast hb
    have := mul_le_mul_of_nonneg_right hb' hu.le
    linarith
  · by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    have hb' : (b₁ : ℝ) < b := by exact_mod_cast hb
    have h3 : ((b : ℝ) - b₁) * (a₁ - a₀) ≤ (b₁ - b₀) * (a - a₁) := by
      have : (((b - b₁) * (a₁ - a₀) : ℕ) : ℝ) ≤ ((b₁ - b₀) * (a - a₁) : ℕ) := by exact_mod_cast h
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hb.le, Nat.cast_sub h0, Nat.cast_sub h2,
        Nat.cast_sub h1] at this
    have h4 : ((b₁ : ℝ) - b₀) * z⁻¹ < a₁ - a₀ := by linarith
    have h5 : (a : ℝ) - a₁ < (b - b₁) * z⁻¹ := by linarith
    have h6 := mul_lt_mul_of_pos_left h4 (sub_pos.2 hb')
    have h7 := mul_le_mul_of_nonneg_left h5.le (sub_nonneg.2 h2')
    linarith

theorem push_nil (a b : ℕ) : push a b .nil = .cons a b .nil := rfl

theorem push_cons (a b a₁ b₁ : ℕ) (t : Stk) : push a b (.cons a₁ b₁ t) =
    bif Nat.ble ((b - b₁) * (a₁ - t.ta)) ((b₁ - t.tb) * (a - a₁)) then push a b t
      else .cons a b (.cons a₁ b₁ t) := rfl

theorem push_spec {a b : ℕ} {s : Stk} (hs : s.Good) (ha : s.ta ≤ a) :
    (push a b s).Good ∧ (push a b s).ta = a ∧
      ∀ z x : ℝ, 0 < z → (Dom z x s ∨ x ≤ a - b / z) → Dom z x (push a b s) := by
  induction s with
  | nil =>
    rw [push_nil]
    exact ⟨⟨Nat.zero_le _, Nat.zero_le _, trivial⟩, rfl, fun z x _ h ↦ h.symm⟩
  | cons a₁ b₁ t ih =>
    obtain ⟨h1, h2, h3⟩ := hs
    simp only [Stk.ta_cons] at ha
    rw [push_cons]
    cases hc : Nat.ble ((b - b₁) * (a₁ - t.ta)) ((b₁ - t.tb) * (a - a₁)) with
    | true =>
      rw [Bool.cond_true]
      obtain ⟨i1, i2, i3⟩ := ih h3 (h1.trans ha)
      refine ⟨i1, i2, fun z x hz h ↦ i3 z x hz ?_⟩
      rcases h with (h | h) | h
      · rcases middle_line hz h1 ha h2 (Nat.le_of_ble_eq_true hc) with h4 | h4
        · exact .inl ((Dom.top t).mono (h.trans h4))
        · exact .inr (h.trans h4)
      · exact .inl h
      · exact .inr h
    | false =>
      rw [Bool.cond_false]
      refine ⟨⟨ha, ?_, h1, h2, h3⟩, rfl, fun z x _ h ↦ h.symm⟩
      rw [← Bool.not_eq_true, Nat.ble_eq, not_le] at hc
      by_contra hb
      have hb : b - b₁ = 0 := Nat.sub_eq_zero_of_le (not_le.1 hb).le
      rw [hb, zero_mul] at hc
      exact absurd hc (Nat.not_lt_zero _)

/-- `(α, ℓ, γ)` is one of the lines. -/
def Lines.Mem (α l g : ℕ) : Lines → Prop
  | .nil => False
  | .cons α' l' g' t => (α = α' ∧ l = l' ∧ g = g') ∨ t.Mem α l g

/-- The lines are ordered by `α`, starting from `α₀`. -/
def Lines.Sorted : Lines → ℕ → Prop
  | .nil, _ => True
  | .cons α _ _ t, α₀ => α₀ ≤ α ∧ t.Sorted α

theorem memLines_sound {α l g : ℕ} {L : Lines} (h : memLines α l g L = true) : L.Mem α l g := by
  induction L with
  | nil => exact absurd h (by simp [memLines])
  | cons α' l' g' t ih =>
    have h1 : memLines α l g (.cons α' l' g' t) =
      (((α == α') && ((l == l') && (g == g'))) || memLines α l g t) := rfl
    rw [h1] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    exact h.imp id ih

theorem sortedLines_sound {L : Lines} {α₀ : ℕ} (h : sortedLines L α₀ = true) : L.Sorted α₀ := by
  induction L generalizing α₀ with
  | nil => trivial
  | cons α' l' g' t ih =>
    have h1 : sortedLines (.cons α' l' g' t) α₀ = (Nat.ble α₀ α' && sortedLines t α') := rfl
    rw [h1, Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1, ih h.2⟩

/-- The value of a line at `z`, for the multipliers `w, q, σ` (in units, times `U`). -/
noncomputable def lineVal (w q σ α l g : ℕ) (z : ℝ) : ℝ :=
  ((α : ℝ) - w) - ((l : ℝ) + σ + q * g / U) / z

theorem hull_cons (w q σ α l g : ℕ) (t : Lines) (s : Stk) : hull w q σ (.cons α l g t) s =
    hull w q σ t (bif Nat.ble (α - w) (l + σ + q * g / 1000000000000) then s
      else push (α - w) (l + σ + q * g / 1000000000000) s) := rfl

theorem hull_spec (w q σ : ℕ) (L : Lines) {α₀ : ℕ} {s : Stk} (hL : L.Sorted α₀) (hs : s.Good)
    (hsa : s.ta ≤ α₀ - w) : (hull w q σ L s).Good ∧ ∀ z x : ℝ, 0 < z → z ≤ 1 →
      (Dom z x s ∨ ∃ α l g, L.Mem α l g ∧ x ≤ lineVal w q σ α l g z) →
      Dom z x (hull w q σ L s) := by
  induction L generalizing α₀ s with
  | nil => exact ⟨hs, fun z x _ _ h ↦ h.elim id fun ⟨_, _, _, h, _⟩ ↦ h.elim⟩
  | cons α l g t ih =>
    obtain ⟨h1, h2⟩ := hL
    rw [hull_cons]
    have hsa' : s.ta ≤ α - w := hsa.trans (Nat.sub_le_sub_right h1 w)
    have hval : ∀ z : ℝ, 0 < z → lineVal w q σ α l g z ≤
        ((α - w : ℕ) : ℝ) - ((l + σ + q * g / 1000000000000 : ℕ) : ℝ) / z := by
      intro z hz
      have e1 : (α : ℝ) - w ≤ ((α - w : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add]
        exact_mod_cast Nat.sub_le_iff_le_add.1 le_rfl
      have e2 : ((l + σ + q * g / 1000000000000 : ℕ) : ℝ) ≤ (l : ℝ) + σ + q * g / U := by
        have := natDiv_le (q * g) 1000000000000
        have e3 : ((q * g / 1000000000000 : ℕ) : ℝ) ≤ (q : ℝ) * g / U := by
          refine le_trans this (le_of_eq ?_)
          push_cast; ring
        push_cast at e3 ⊢
        linarith
      have e3 : ((l + σ + q * g / 1000000000000 : ℕ) : ℝ) / z ≤ ((l : ℝ) + σ + q * g / U) / z := by
        gcongr
      unfold lineVal
      linarith
    cases hc : Nat.ble (α - w) (l + σ + q * g / 1000000000000) with
    | true =>
      rw [Bool.cond_true]
      obtain ⟨i1, i2⟩ := ih h2 hs hsa'
      refine ⟨i1, fun z x hz hz1 h ↦ i2 z x hz hz1 ?_⟩
      rcases h with h | ⟨α', l', g', ⟨rfl, rfl, rfl⟩ | h3, h4⟩
      · exact .inl h
      · left
        refine Dom.of_nonpos (h4.trans ((hval z hz).trans ?_)) s
        have h5 : ((α' - w : ℕ) : ℝ) ≤ ((l' + σ + q * g' / 1000000000000 : ℕ) : ℝ) :=
          Nat.cast_le.2 (Nat.le_of_ble_eq_true hc)
        have h6 : ((l' + σ + q * g' / 1000000000000 : ℕ) : ℝ) ≤
            ((l' + σ + q * g' / 1000000000000 : ℕ) : ℝ) / z := by
          rw [le_div_iff₀ hz]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) hz1
        linarith
      · exact .inr ⟨_, _, _, h3, h4⟩
    | false =>
      rw [Bool.cond_false]
      obtain ⟨p1, p2, p3⟩ := push_spec (b := l + σ + q * g / 1000000000000) hs hsa'
      obtain ⟨i1, i2⟩ := ih h2 p1 p2.le
      refine ⟨i1, fun z x hz hz1 h ↦ i2 z x hz hz1 ?_⟩
      rcases h with h | ⟨α', l', g', ⟨rfl, rfl, rfl⟩ | h3, h4⟩
      · exact .inl (p3 z x hz (.inl h))
      · exact .inl (p3 z x hz (.inr (h4.trans (hval z hz))))
      · exact .inr ⟨_, _, _, h3, h4⟩

/-! ### The multipliers of a row as real numbers -/

/-- The multipliers of the row, as real numbers; the classes are the elements of `R.sides`. -/
noncomputable def RowN.mult (R : RowN) : Mult Side where
  e := ((R.eP : ℝ) - R.eN) / U
  s := ((R.sP : ℝ) - R.sN) / U
  w := (R.w : ℝ) / U
  n := (R.n : ℝ) / U
  al c := (c.al : ℝ) / U
  el c := (c.el : ℝ) / U
  ga c := (c.ga : ℝ) / U

theorem mult_ok (R : RowN) (N : Set Side) : R.mult.Ok N where
  w := by simp only [RowN.mult]; positivity
  n := by simp only [RowN.mult]; positivity
  al _ _ := by simp only [RowN.mult]; positivity
  el _ _ := by simp only [RowN.mult]; positivity
  ga _ _ := by simp only [RowN.mult]; positivity

/-- Soundness of `wBound`. -/
theorem wBound_sound {R : RowN} {κ : ℝ} (hκ : (R.kw : ℝ) / U ≤ 2 * κ * R.mult.w) (hkw : 0 < R.kw)
    (hsort : R.lines.Sorted 0) (hmem : ∀ c ∈ R.sides, R.lines.Mem c.al c.el c.ga)
    {w q σ : ℕ} (hσ : σ ≤ R.n) :
    WB R.mult κ {c | c ∈ R.sides} ((w : ℝ) / U) ((q : ℝ) / U)
      ((wBound R.kw R.lines w q σ : ℝ) / U) := by
  set s := hull w q σ R.lines .nil with hs
  obtain ⟨g1, g2⟩ := hull_spec w q σ R.lines (s := .nil) hsort trivial (Nat.zero_le _)
  have hkwR : (0 : ℝ) < R.kw := by exact_mod_cast hkw
  have hκw : 0 < 2 * κ * R.mult.w := lt_of_lt_of_le (by positivity) hκ
  refine ⟨(σ : ℝ) / U, ((σ : ℝ) / U) ^ 2 / (2 * κ * R.mult.w), fun z ↦ PsiS z s, fun z ↦ psiS z s,
    by positivity, ?_, ?_, fun z hz ↦ PsiS_deriv hz s, fun y z hy hyz ↦ psiS_mono hy hyz s,
    fun z _ ↦ psiS_nonneg z s, fun z _ ↦ PsiS_nonneg z s, ?_, ?_⟩
  · simp only [RowN.mult]
    gcongr
  · intro u _
    rw [le_div_iff₀ hκw]
    nlinarith [sq_nonneg ((σ : ℝ) / U - κ * R.mult.w * u)]
  · intro c hc z hz hz1
    have h1 := (g2 z _ hz hz1 (.inr ⟨_, _, _, hmem c hc, le_rfl⟩)).le_psiS g1
    have h2 := mul_le_mul_of_nonneg_right h1 hz.le
    refine le_trans (le_of_eq ?_) h2
    simp only [lineVal, RowN.mult]
    field_simp
  · have h1 := PsiS_le_area s
    have h2 : (wBound R.kw R.lines w q σ : ℝ) = w + ((σ * σ / R.kw : ℕ) + 1) + area s := by
      have : wBound R.kw R.lines w q σ = w + (σ * σ / R.kw + 1) + area s := rfl
      rw [this]; push_cast; ring
    have h3 : (σ : ℝ) * σ / R.kw ≤ (σ * σ / R.kw : ℕ) + 1 := by
      have := Nat.lt_div_mul_add (a := σ * σ) hkw
      rw [div_le_iff₀ hkwR]
      have h4 : (((σ * σ : ℕ)) : ℝ) < ((σ * σ / R.kw * R.kw + R.kw : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h4 ⊢
      linarith
    have h4 : ((σ : ℝ) / U) ^ 2 / (2 * κ * R.mult.w) ≤ ((σ : ℝ) * σ / R.kw) / U := by
      calc ((σ : ℝ) / U) ^ 2 / (2 * κ * R.mult.w) ≤ ((σ : ℝ) / U) ^ 2 / (R.kw / U) := by gcongr
        _ = ((σ : ℝ) * σ / R.kw) / U := by field_simp
    rw [h2, le_div_iff₀ (by norm_num)]
    have h5 : ((σ : ℝ) / U) ^ 2 / (2 * κ * R.mult.w) * U ≤ (σ : ℝ) * σ / R.kw := by
      rwa [le_div_iff₀ (by norm_num)] at h4
    have h6 : (w : ℝ) / U * U = w := by field_simp
    linarith

end TriangleGame.GroupModel.Chk
