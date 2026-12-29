module

public import TriangleGame.Row.CertCheck
public import TriangleGame.GroupModel.Sound1

/-!
# Soundness of the checker for `KindBound`

Each function of `CertCheck.lean` gets a lemma that says which real number it bounds. `kindBound_of_lineOk` is the
result.
-/

@[expose] public section

namespace TriangleGame.Row.Cert

open GroupModel.Chk (lnl lnl_le)

/-! ### Logarithms -/

theorem den_div_num {x : ℚ} (h0 : 0 < x) : ((x.den : ℝ) / (x.num.toNat : ℝ)) = (x : ℝ)⁻¹ := by
  have h1 : 0 < x.num := Rat.num_pos.2 h0
  have h2 : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by
    have : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg h1.le
    exact_mod_cast this
  rw [h2, Rat.cast_def x, inv_div]

theorem num_le_den {x : ℚ} (h0 : 0 < x) (h1 : x ≤ 1) : 0 < x.num.toNat ∧ x.num.toNat ≤ x.den := by
  have h2 : 0 < x.num := Rat.num_pos.2 h0
  have h3 : x.num ≤ x.den := by
    have := Rat.num_div_den x
    have h4 : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    rw [← this, div_le_one h4] at h1
    exact_mod_cast h1
  omega

theorem lnLo_le {x : ℚ} (h0 : 0 < x) (h1 : x ≤ 1) : (lnLo x : ℝ) ≤ -Real.log x := by
  obtain ⟨h2, h3⟩ := num_le_den h0 h1
  have h4 := lnl_le h2 h3
  rw [den_div_num h0, Real.log_inv] at h4
  unfold lnLo
  push_cast
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem le_lnHi' {x : ℚ} (h0 : 0 < x) (e : ℕ) : -Real.log x ≤ lnHi' x e := by
  have hx : (0 : ℝ) < x := by exact_mod_cast h0
  unfold lnHi'
  split_ifs with h
  · have h1 : 0 < x.den := x.den_pos
    have h4 := lnl_le h1 h
    have h5 : ((x.num.toNat * 2 ^ e : ℕ) : ℝ) / x.den = x * 2 ^ e := by
      have := den_div_num h0
      push_cast
      rw [mul_div_right_comm, ← inv_div (x.den : ℝ), this, inv_inv]
    rw [h5, Real.log_mul hx.ne' (by positivity), Real.log_pow] at h4
    have h6 := Real.log_two_lt_d9
    have h7 : (e : ℝ) * Real.log 2 ≤ e * (6931471808 / 10000000000) :=
      mul_le_mul_of_nonneg_left (by norm_num at h6 ⊢; linarith) (Nat.cast_nonneg _)
    have h8 : (lnl (x.num.toNat * 2 ^ e) x.den : ℝ) / 1000000000000 ≤ Real.log x + e * Real.log 2 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    push_cast at h8 ⊢
    linarith
  · have := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
    rw [Real.log_inv] at this
    push_cast
    rw [one_div]
    linarith

theorem le_lnHi {x : ℚ} (h0 : 0 < x) : -Real.log x ≤ lnHi x := by
  unfold lnHi
  split_ifs with h
  · simp [h]
  · exact le_lnHi' h0 _

theorem cut_mem (x : ℚ) : 0 < cut x ∧ cut x ≤ 1 := by
  unfold cut
  split_ifs with h
  · exact h
  · norm_num

/-- The tangent of the logarithm at `a`, for `x = e^{-u}`. -/
theorem neg_le_tangent {a : ℚ} (h0 : 0 < a) (h1 : a ≤ 1) (u : ℝ) :
    -u ≤ Real.exp (-u) / a - 1 - lnLo a := by
  have ha : (0 : ℝ) < a := by exact_mod_cast h0
  have h2 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-u)) ha)
  rw [Real.log_div (Real.exp_pos _).ne' ha.ne', Real.log_exp] at h2
  have h3 := lnLo_le h0 h1
  linarith

/-- The tangent of `f ln (1 / f)` at `c`. -/
theorem negMulLog_le {f c lam : ℝ} (hf : 0 ≤ f) (hc : 0 < c) (hl : -Real.log c ≤ lam) :
    Real.negMulLog f ≤ c + f * (lam - 1) := by
  rcases hf.eq_or_lt with rfl | hf
  · simp [hc.le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hc hf)
    rw [Real.log_div hc.ne' hf.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hf.le
    have h3 : f * (c / f - 1) = c - f := by field_simp
    have h4 := mul_le_mul_of_nonneg_left hl hf.le
    rw [Real.negMulLog]
    nlinarith

/-! ### The terms `rest` -/

theorem rest_le {r : Side} (hr : r.Cond) {w q s a b : ℚ} (hq : 0 ≤ q) (hs : 0 ≤ s) (hs' : s ≤ r.om * r.z)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) {f U V : ℝ} (hV : 0 ≤ V) (hU : V ≤ U) :
    r.rest w q f U V + (w + r.al) * f ≤ restVal r w q s a b := by
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have hsR' : (s : ℝ) ≤ r.om * r.z := by exact_mod_cast hs'
  have hz : (0 : ℝ) < r.z := by exact_mod_cast hr.z_pos
  have hl : (0 : ℝ) ≤ r.l := by exact_mod_cast hr.l_nonneg
  have hg : (0 : ℝ) ≤ r.ga := by exact_mod_cast hr.ga_nonneg
  have h1 : (s : ℝ) * (U - 7 * r.z) ≤ r.om * max (r.z * U - 7 * (r.z : ℝ) ^ 2) 0 := by
    have e1 : max (r.z * U - 7 * (r.z : ℝ) ^ 2) 0 = r.z * max (U - 7 * r.z) 0 := by
      rw [mul_max_of_nonneg _ _ hz.le]; congr 1 <;> ring
    rw [e1, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) hsR).trans
      (mul_le_mul_of_nonneg_right hsR' (le_max_right _ _))
  have h2 := mul_le_mul_of_nonneg_left (neg_le_tangent ha ha' U) (add_nonneg hl hsR)
  have h3 := mul_le_mul_of_nonneg_left (neg_le_tangent hb hb' V) (mul_nonneg hg hq')
  have hX : 0 < Real.exp (-U) := Real.exp_pos _
  have hXY : Real.exp (-U) ≤ Real.exp (-V) := Real.exp_le_exp.2 (by linarith)
  have hY : Real.exp (-V) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold Side.rest restVal
  push_cast
  set X := Real.exp (-U)
  set Y := Real.exp (-V)
  set B : ℝ := r.ga * q / b - r.al1 with hB
  set A : ℝ := r.ga * q / b + (r.l + s) / a + w with hA
  have h4 : (0 : ℝ) ≤ max 0 (max B A) := le_max_left _ _
  have h5 : B ≤ max 0 (max B A) := (le_max_left _ _).trans (le_max_right _ _)
  have h6 : A ≤ max 0 (max B A) := (le_max_right _ _).trans (le_max_right _ _)
  set M := max 0 (max B A)
  have h7 : A * X + B * (Y - X) ≤ M := by
    have e1 := mul_le_mul_of_nonneg_right h6 hX.le
    have e2 := mul_le_mul_of_nonneg_right h5 (sub_nonneg.2 hXY)
    have e3 := mul_le_mul_of_nonneg_left hY h4
    linarith
  have h8 : A * X + B * (Y - X) = r.ga * q * (Y / b) + (r.l + s) * (X / a) + w * X - r.al1 * (Y - X) := by
    rw [hA, hB]; ring
  linarith

theorem restSup_ge {r : Side} (hr : r.Cond) {ez w q : ℚ} (hq : 0 ≤ q) {f U V : ℝ} (hV : 0 ≤ V) (hU : V ≤ U) :
    r.rest w q f U V + (w + r.al) * f ≤ restSup r ez w q := by
  have h0 : 0 ≤ r.om * r.z := mul_nonneg hr.om_nonneg hr.z_pos.le
  unfold restSup
  dsimp only
  split_ifs
  all_goals
    exact rest_le hr hq (le_max_left _ _) (max_le h0 (min_le_right _ _)) (cut_mem _).1 (cut_mem _).2
      (cut_mem _).1 (cut_mem _).2 hV hU

/-! ### The plays -/

theorem le_typeA {k w : ℚ} (hk : 0 ≤ k) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * (k * t - 2 * w) ≤ typeA k w := by
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  unfold typeA
  split_ifs with h2 h3
  · have h2' : (k : ℝ) ≤ 2 * w := by exact_mod_cast h2
    push_cast
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
  · have h3' : 2 * (w : ℝ) ≤ -k := by exact_mod_cast h3
    push_cast
    nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ -2 * w - k * (1 - t) by nlinarith)]
  · push Not at h2 h3
    have h4 : 0 < k := by linarith
    have h4' : (0 : ℝ) < k := by exact_mod_cast h4
    push_cast
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg ((k : ℝ) - 2 * w - 2 * k * (1 - t))]

theorem le_typeB {k w e : ℚ} (he : 0 ≤ e) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * (2 * e + (k - w - e) * t) ≤ typeB k w e := by
  have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
  unfold typeB
  split_ifs with h2
  · have h2' : (k : ℝ) - w - e ≤ 2 * e := by exact_mod_cast h2
    push_cast
    nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ 2 * e - (1 - t) * (k - w - e) by nlinarith)]
  · push Not at h2
    have h3 : 0 < k - w - e := by linarith
    have h3' : (0 : ℝ) < k - w - e := by exact_mod_cast h3
    push_cast
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg ((k : ℝ) - w + e - 2 * (k - w - e) * (1 - t))]

/-- Only plays with `ρ = 1 - t` and with `ρ = h(t)` matter. -/
theorem bracket_le {k w e : ℚ} (hk : 0 ≤ k) (he : 0 ≤ e) {σ t ρ : ℝ} (hσ : (k : ℝ) ≤ 2 * σ) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (h2 : hfun t ≤ ρ) (h3 : ρ ≤ 1) :
    k * (t * (1 - t)) + 2 * e * max (1 - t - ρ) 0 - 2 * σ * max (ρ - 1 + t) 0 - 2 * ρ * w
      ≤ max (typeA k w) (typeB k w e) := by
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Rat.cast_max]
  rcases le_total (1 - t) ρ with h | h
  · rw [max_eq_right (by linarith : 1 - t - ρ ≤ 0), max_eq_left (by linarith : 0 ≤ ρ - 1 + t)]
    refine le_trans ?_ (le_max_left _ _)
    have h4 := le_typeA (w := w) hk (t := 1 - ρ) (by linarith) (by linarith)
    refine le_trans ?_ h4
    have h5 : 0 ≤ (ρ - 1 + t) * (2 * σ - k * (ρ - t)) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  · rw [max_eq_left (by linarith : 0 ≤ 1 - t - ρ), max_eq_right (by linarith : ρ - 1 + t ≤ 0)]
    have hA := le_typeA (w := w) hk h0 h1
    have hB := le_typeB (k := k) (w := w) he h0 h1
    unfold hfun at h2
    rcases le_total ((e : ℝ) + w) 0 with h5 | h5
    · refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ hA
      nlinarith [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 h5)]
    · refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ hB
      nlinarith [mul_nonneg (sub_nonneg.2 h2) h5]

theorem affine_le_max {A B x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) : A + B * x ≤ max (A + B * a) (A + B * b) := by
  rcases le_total 0 B with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- The plays at one kind, for `f` in an interval: the ends suffice. -/
theorem plays_le {r : Side} (hr : r.Cond) {w c f₁ f₂ : ℚ} (hc : 0 < c) (hf₂ : f₂ ≤ 1) {q W f t ρ : ℝ} (hq : 0 ≤ q)
    (hf : 0 ≤ f) (h1 : f₁ ≤ f) (h2 : f ≤ f₂) (ht : 0 ≤ t) (ht' : t ≤ 1) (hρ : hfun t ≤ ρ) (hρ' : ρ ≤ 1) :
    q * (r.br t ρ f - 2 * ρ * w) - W * f ≤
      max (q * playVal r w f₁ c (lnHi c) - W * f₁) (q * playVal r w f₂ c (lnHi c) - W * f₂) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hf₂' : (f₂ : ℝ) ≤ 1 := by exact_mod_cast hf₂
  have hg : (0 : ℝ) ≤ r.ga := by exact_mod_cast hr.ga_nonneg
  have hk : 0 ≤ r.K - r.al := sub_nonneg.2 hr.K_ge
  have hσ : ((r.K - r.al : ℚ) : ℝ) ≤ 2 * r.sg := by have := hr.sg_ge'; push_cast; linarith
  have hL := mul_le_mul_of_nonneg_left (negMulLog_le hf hc' (le_lnHi hc)) hg
  set m₁ := max (1 - t - ρ) 0
  set m₂ := max (ρ - 1 + t) 0
  have key : ∀ x : ℚ, x ≤ 1 → r.ga * (c + x * (lnHi c - 1)) - (1 - x) + ((r.K - r.al) * (t * (1 - t))
      + 2 * r.al1 * (1 - x) * m₁ - 2 * r.sg * m₂ - 2 * ρ * w) ≤ (playVal r w x c (lnHi c) : ℝ) := by
    intro x hx
    have := bracket_le (w := w) (e := r.al1 * (1 - x)) hk (mul_nonneg hr.al1_pos.le (sub_nonneg.2 hx)) hσ ht ht' hρ hρ'
    unfold playVal
    push_cast at this ⊢
    linarith
  have h3 := mul_le_mul_of_nonneg_left (key f₁ (by exact_mod_cast (h1.trans h2).trans hf₂')) hq
  have h4 := mul_le_mul_of_nonneg_left (key f₂ hf₂) hq
  have h5 := affine_le_max (A := q * (r.ga * c - 1 + ((r.K - r.al) * (t * (1 - t)) + 2 * r.al1 * m₁ - 2 * r.sg * m₂
    - 2 * ρ * w))) (B := q * (r.ga * (lnHi c - 1) + 1 - 2 * r.al1 * m₁) - W) h1 h2
  have h6 : q * (r.br t ρ f - 2 * ρ * w) ≤ q * (r.ga * (c + f * (lnHi c - 1)) - (1 - f) + ((r.K - r.al) * (t * (1 - t))
      + 2 * r.al1 * (1 - f) * m₁ - 2 * r.sg * m₂ - 2 * ρ * w)) := by
    refine mul_le_mul_of_nonneg_left ?_ hq
    unfold Side.br Side.N
    linarith
  refine le_trans (by linarith) (h5.trans (max_le_max ?_ ?_)) <;> linarith

/-! ### One box -/

/-- `x` is below the right end of an interval; `none` stands for `∞`. -/
def Below (x : ℝ) : Option ℚ → Prop
  | none => True
  | some b => x ≤ b

theorem half_le {r o : Side} (hr : r.Cond) (ho : o.Cond) {ez w w' q₁ f₁ f₂ c₁ c₂ : ℚ} {q₂ : Option ℚ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq₁ : 0 ≤ q₁) (hf₂ : f₂ ≤ 1) (hs : slopeOk o w' q₂ f₁ f₂ c₂ = true)
    {q f U V t ρ : ℝ} (hq : q₁ ≤ q) (hq' : Below q q₂) (hf : 0 ≤ f) (h1 : f₁ ≤ f) (h2 : f ≤ f₂)
    (hV : 0 ≤ V) (hU : V ≤ U) (ht : 0 ≤ t) (ht' : t ≤ 1) (hρ : hfun t ≤ ρ) (hρ' : ρ ≤ 1) :
    r.rest w q f U V + q * (o.br t ρ f - 2 * ρ * w') ≤ halfVal r o ez w w' q₁ q₂ f₁ f₂ c₁ c₂ := by
  have hgV : 0 ≤ r.ga * V := mul_nonneg (by exact_mod_cast hr.ga_nonneg) hV
  have atEnd : ∀ (x c : ℚ), 0 < c → 0 ≤ x →
      r.rest w x f U V + x * (o.br t ρ f - 2 * ρ * w') ≤ endVal r o ez w w' x f₁ f₂ c := by
    intro x c hc hx
    have e1 := restSup_ge (ez := ez) (w := w) (f := f) hr hx hV hU
    have e2 := plays_le (w := w') (q := x) (W := w + r.al) ho hc hf₂ (by exact_mod_cast hx) hf h1 h2 ht ht' hρ hρ'
    unfold endVal
    push_cast
    linarith
  have hlin : ∀ x : ℝ, r.rest w x f U V + x * (o.br t ρ f - 2 * ρ * w') =
      r.rest w 0 f U V + (o.br t ρ f - 2 * ρ * w' - r.ga * V) * x := by
    intro x; unfold Side.rest; ring
  cases q₂ with
  | none =>
    refine le_trans ?_ (atEnd q₁ c₁ hc₁ hq₁)
    rw [hlin q, hlin q₁]
    simp only [slopeOk, Bool.and_eq_true, decide_eq_true_eq] at hs
    have e2 := plays_le (w := w') (q := 1) (W := 0) ho hc₂ hf₂ zero_le_one hf h1 h2 ht ht' hρ hρ'
    have e3 : (playVal o w' f₁ c₂ (lnHi c₂) : ℝ) ≤ 0 := by exact_mod_cast hs.1
    have e4 : (playVal o w' f₂ c₂ (lnHi c₂) : ℝ) ≤ 0 := by exact_mod_cast hs.2
    have e5 : o.br t ρ f - 2 * ρ * w' ≤ 0 := by
      have := e2.trans (max_le (c := 0) (by linarith) (by linarith))
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hq) (show 0 ≤ -(o.br t ρ f - 2 * ρ * w' - r.ga * V) by linarith)]
  | some q₂ =>
    have hq'' : q ≤ q₂ := hq'
    have hq₂ : 0 ≤ q₂ := by
      have : (0 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
      exact_mod_cast (this.trans hq).trans hq''
    rw [hlin q]
    refine (affine_le_max hq hq'').trans ?_
    unfold halfVal
    push_cast
    refine max_le_max ?_ ?_
    · rw [← hlin]; exact atEnd q₁ c₁ hc₁ hq₁
    · rw [← hlin]; exact atEnd q₂ c₂ hc₂ hq₂

/-- The claim of `KindBound` at one point. -/
def Good (L : Line) (p q f g : ℝ) : Prop :=
  ∃ w w' s s' : ℝ,
    (∀ t ρ : ℝ, 0 ≤ t → t ≤ 1 → hfun t ≤ ρ → ρ ≤ 1 → L.a.br t ρ g - 2 * ρ * w ≤ s) ∧
    (∀ t ρ : ℝ, 0 ≤ t → t ≤ 1 → hfun t ≤ ρ → ρ ≤ 1 → L.b.br t ρ f - 2 * ρ * w' ≤ s') ∧
    ∀ U V U' V' : ℝ, 0 ≤ V → V ≤ U → 0 ≤ V' → V' ≤ U' → f ≤ Real.exp (-U) → g ≤ Real.exp (-U') →
      L.a.rest w q f U V + p * s + L.b.rest w' p g U' V' + q * s' ≤ L.y0

/-- The values of the bracket of the plays. -/
def vals (r : Side) (w f : ℝ) : Set ℝ :=
  {x | ∃ t ρ : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ hfun t ≤ ρ ∧ ρ ≤ 1 ∧ x = r.br t ρ f - 2 * ρ * w}

theorem vals_nonempty (r : Side) (w f : ℝ) : (vals r w f).Nonempty :=
  ⟨_, 0, 1, le_rfl, zero_le_one, by simp [hfun], le_rfl, rfl⟩

theorem vals_bdd {r : Side} (hr : r.Cond) (w : ℚ) {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) : BddAbove (vals r w f) := by
  refine ⟨max (1 * playVal r w 0 1 (lnHi 1) - 0 * (0 : ℚ)) (1 * playVal r w 1 1 (lnHi 1) - 0 * (1 : ℚ)), ?_⟩
  rintro x ⟨t, ρ, h1, h2, h3, h4, rfl⟩
  have := plays_le (w := w) (c := 1) (f₁ := 0) (f₂ := 1) (q := 1) (W := 0) (f := f) hr one_pos le_rfl zero_le_one hf
    (by simpa using hf) (by simpa using hf') h1 h2 h3 h4
  linarith

theorem add_mul_sSup_le {S : Set ℝ} (hS : S.Nonempty) {R q c : ℝ} (hq : 0 ≤ q)
    (h : ∀ x ∈ S, R + q * x ≤ c) : R + q * sSup S ≤ c := by
  rcases hq.eq_or_lt with rfl | hq
  · obtain ⟨x, hx⟩ := hS
    simpa using h x hx
  · have : sSup S ≤ (c - R) / q := csSup_le hS fun x hx ↦ by
      rw [le_div_iff₀ hq]; linarith [h x hx]
    rw [le_div_iff₀ hq] at this
    linarith

theorem leaf_sound {L : Line} (ha : L.a.Cond) (hb : L.b.Cond) {ea eb w w' c₁ c₂ d₁ d₂ p₁ q₁ f₁ f₂ g₁ g₂ : ℚ}
    {p₂ q₂ : Option ℚ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h : leafOk L ea eb w w' c₁ c₂ d₁ d₂ p₁ p₂ q₁ q₂ f₁ f₂ g₁ g₂ = true) {p q f g : ℝ}
    (hp : p₁ ≤ p) (hp' : Below p p₂) (hq : q₁ ≤ q) (hq' : Below q q₂) (hf : f₁ ≤ f) (hf' : f ≤ f₂)
    (hg : g₁ ≤ g) (hg' : g ≤ g₂) : Good L p q f g := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have hp0 : 0 ≤ p := le_trans (by exact_mod_cast h1) hp
  have hq0 : 0 ≤ q := le_trans (by exact_mod_cast h2) hq
  have hf0 : 0 ≤ f := le_trans (by exact_mod_cast h3) hf
  have hg0 : 0 ≤ g := le_trans (by exact_mod_cast h5) hg
  have hf1 : f ≤ 1 := hf'.trans (by exact_mod_cast h4)
  have hg1 : g ≤ 1 := hg'.trans (by exact_mod_cast h6)
  have h9' : (halfVal L.a L.b ea w w' q₁ q₂ f₁ f₂ c₁ c₂ : ℝ) + halfVal L.b L.a eb w' w p₁ p₂ g₁ g₂ d₁ d₂ ≤ L.y0 := by
    exact_mod_cast h9
  refine ⟨w, w', sSup (vals L.a w g), sSup (vals L.b w' f), ?_, ?_, ?_⟩
  · exact fun t ρ e1 e2 e3 e4 ↦ le_csSup (vals_bdd ha w hg0 hg1) ⟨t, ρ, e1, e2, e3, e4, rfl⟩
  · exact fun t ρ e1 e2 e3 e4 ↦ le_csSup (vals_bdd hb w' hf0 hf1) ⟨t, ρ, e1, e2, e3, e4, rfl⟩
  · intro U V U' V' hV hU hV' hU' _ _
    have i1 := add_mul_sSup_le (vals_nonempty L.b w' f) (R := L.a.rest w q f U V) hq0 (by
      rintro x ⟨t, ρ, e1, e2, e3, e4, rfl⟩
      exact half_le (ez := ea) ha hb hc₁ hc₂ h2 h4 h7 hq hq' hf0 hf hf' hV hU e1 e2 e3 e4)
    have i2 := add_mul_sSup_le (vals_nonempty L.a w g) (R := L.b.rest w' p g U' V') hp0 (by
      rintro x ⟨t, ρ, e1, e2, e3, e4, rfl⟩
      exact half_le (ez := eb) hb ha hd₁ hd₂ h1 h6 h8 hp hp' hg0 hg hg' hV' hU' e1 e2 e3 e4)
    linarith

/-! ### The subdivision -/

theorem tree_sound {L : Line} (ha : L.a.Cond) (hb : L.b.Cond) {ea eb : ℚ} (T : Tr) :
    ∀ {p₁ q₁ f₁ f₂ g₁ g₂ : ℚ} {p₂ q₂ : Option ℚ}, T.ok L ea eb p₁ p₂ q₁ q₂ f₁ f₂ g₁ g₂ = true →
      ∀ {p q f g : ℝ}, p₁ ≤ p → Below p p₂ → q₁ ≤ q → Below q q₂ → f₁ ≤ f → f ≤ f₂ → g₁ ≤ g → g ≤ g₂ →
        Good L p q f g := by
  induction T with
  | lf w w' c₁ c₂ d₁ d₂ =>
    intro p₁ q₁ f₁ f₂ g₁ g₂ p₂ q₂ h p q f g
    exact leaf_sound ha hb (cut_mem _).1 (cut_mem _).1 (cut_mem _).1 (cut_mem _).1 h
  | sp m l r il ir =>
    intro p₁ q₁ f₁ f₂ g₁ g₂ p₂ q₂ h p q f g h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Tr.ok, Bool.and_eq_true] at h
    rcases le_total p (((m : ℚ) / 1048576 : ℚ) : ℝ) with hm | hm
    · exact il h.1 h1 hm h3 h4 h5 h6 h7 h8
    · exact ir h.2 hm h2 h3 h4 h5 h6 h7 h8
  | sq m l r il ir =>
    intro p₁ q₁ f₁ f₂ g₁ g₂ p₂ q₂ h p q f g h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Tr.ok, Bool.and_eq_true] at h
    rcases le_total q (((m : ℚ) / 1048576 : ℚ) : ℝ) with hm | hm
    · exact il h.1 h1 h2 h3 hm h5 h6 h7 h8
    · exact ir h.2 h1 h2 hm h4 h5 h6 h7 h8
  | sf m l r il ir =>
    intro p₁ q₁ f₁ f₂ g₁ g₂ p₂ q₂ h p q f g h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Tr.ok, Bool.and_eq_true] at h
    rcases le_total f (((m : ℚ) / 1048576 : ℚ) : ℝ) with hm | hm
    · exact il h.1 h1 h2 h3 h4 h5 hm h7 h8
    · exact ir h.2 h1 h2 h3 h4 hm h6 h7 h8
  | sg m l r il ir =>
    intro p₁ q₁ f₁ f₂ g₁ g₂ p₂ q₂ h p q f g h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Tr.ok, Bool.and_eq_true] at h
    rcases le_total g (((m : ℚ) / 1048576 : ℚ) : ℝ) with hm | hm
    · exact il h.1 h1 h2 h3 h4 h5 h6 h7 hm
    · exact ir h.2 h1 h2 h3 h4 h5 h6 hm h8

/-- A subdivision that passes the check proves `KindBound` (`A:cert`, the computer step of part (a)). -/
theorem kindBound_of_lineOk {L : Line} (ha : L.a.Cond) (hb : L.b.Cond) {ea eb : ℕ} {T : Tr}
    (h : lineOk L ea eb T = true) : KindBound L :=
  fun p q f g hp hq hf hf' hg hg' ↦ tree_sound ha hb T h (by simpa using hp) trivial (by simpa using hq) trivial
    (by simpa using hf) (by simpa using hf') (by simpa using hg) (by simpa using hg')

end TriangleGame.Row.Cert
