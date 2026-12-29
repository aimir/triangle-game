module

public import TriangleGame.GroupModel.Sound3
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Soundness of the checker, fourth part: class borders, cells and subdivisions
-/

@[expose] public section

namespace TriangleGame.GroupModel.Chk

open Set Filter Topology

/-- The unit of the checker. -/
local notation "U" => (1000000000000 : ℝ)

theorem le_lnU {z : ℕ} (hz : 0 < z) (hz1 : z ≤ 1000000000000) :
    -Real.log ((z : ℝ) / U) ≤ (lnU z : ℝ) / U := by
  unfold lnU
  beta_reduce
  set e := Nat.add (Nat.log2 (Nat.div 1000000000000 z)) 1 with he
  have h1 : 1000000000000 < Nat.pow 2 e * z := by
    have := Nat.lt_log2_self (n := 1000000000000 / z)
    exact (Nat.div_lt_iff_lt_mul hz).1 this
  have h2 := lnl_le (a := Nat.mul z (Nat.pow 2 e)) (b := 1000000000000) (by norm_num) (by
    have : Nat.mul z (Nat.pow 2 e) = Nat.pow 2 e * z := Nat.mul_comm _ _
    rw [this]; exact h1.le)
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz
  have h3 : ((Nat.mul z (Nat.pow 2 e) : ℕ) : ℝ) / ((1000000000000 : ℕ) : ℝ)
      = (z : ℝ) / U * 2 ^ e := by
    simp only [Nat.mul_eq, Nat.pow_eq]; push_cast; ring
  rw [h3, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
  have h4 : ((Nat.mul e 693147180800 : ℕ) : ℝ) = e * 693147180800 := by
    simp only [Nat.mul_eq]; push_cast; ring
  have h5 : ((Nat.mul e 693147180800 : ℕ) : ℝ) - (lnl (Nat.mul z (Nat.pow 2 e)) 1000000000000 : ℝ)
      ≤ (Nat.sub (Nat.mul e 693147180800) (lnl (Nat.mul z (Nat.pow 2 e)) 1000000000000) : ℕ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast Nat.sub_le_iff_le_add.1 le_rfl
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ h5
  rw [h4]
  have h6 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) e)
  generalize lnl (Nat.mul z (Nat.pow 2 e)) 1000000000000 = L at *
  norm_num at h6 ⊢
  linarith

/-- What the checker verifies for a class. -/
structure SideGood (R : RowN) (ν : ℕ) (c : Side) : Prop where
  mem : R.lines.Mem c.al c.el c.ga
  sb : ∀ w s : ℕ, cornersOk w s c.crn = true →
    SB R.mult ((ν : ℝ) / U) ((R.x : ℝ) / U) c ((w : ℝ) / U) ((s : ℝ) / U - 10000)
  zero : c.lo = 0 → c.ga = 0
  border : ∀ f : ℝ, (c.lo : ℝ) / U ≤ f → f ≤ (c.hi : ℝ) / U → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
    f = (1 - θ) * ((c.lo : ℝ) / U) + θ * ((c.hi : ℝ) / U) ∧
    f + (c.ga : ℝ) / U * -Real.log f ≤ (1 - θ) * ((c.tlo : ℝ) / U) + θ * ((c.thi : ℝ) / U)

theorem tborder {z g T : ℕ} (hz : 0 < z) (hz1 : z ≤ 1000000000000)
    (h : z + g * lnU z / 1000000000000 + 1 ≤ T) :
    (z : ℝ) / U + (g : ℝ) / U * -Real.log ((z : ℝ) / U) ≤ (T : ℝ) / U := by
  have h1 := mul_le_mul_of_nonneg_left (le_lnU hz hz1) (by positivity : 0 ≤ (g : ℝ) / U)
  have h2 : ((g * lnU z : ℕ) : ℝ) ≤ ((g * lnU z / 1000000000000 : ℕ) + 1) * U := by
    have := Nat.lt_div_mul_add (a := g * lnU z) (b := 1000000000000) (by norm_num)
    have h4 : (((g * lnU z : ℕ)) : ℝ) <
      ((g * lnU z / 1000000000000 * 1000000000000 + 1000000000000 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h4 ⊢
    linarith
  have h3 : (z : ℝ) + ((g * lnU z / 1000000000000 : ℕ) : ℝ) + 1 ≤ T := by exact_mod_cast h
  have h4 : (g : ℝ) / U * ((lnU z : ℝ) / U) = ((g * lnU z : ℕ) : ℝ) / U / U := by
    push_cast; ring
  rw [h4] at h1
  have h5 : ((g * lnU z : ℕ) : ℝ) / U ≤ (g * lnU z / 1000000000000 : ℕ) + 1 := by
    rw [div_le_iff₀ (by norm_num)]; exact h2
  have h6 : ((g * lnU z : ℕ) : ℝ) / U / U ≤ ((g * lnU z / 1000000000000 : ℕ) + 1) / U := by
    gcongr
  have h7 : ((z : ℝ) + ((g * lnU z / 1000000000000 : ℕ) + 1)) / U ≤ (T : ℝ) / U := by
    gcongr; linarith
  rw [add_div] at h7
  linarith

theorem sideOk_sound {R : RowN} {ν : ℕ} {c : Side} (hx : R.x ≤ 1000000000000)
    (h : sideOk R ν c = true) (hlt : c.lo < c.hi) (hhi : c.hi ≤ 1000000000000) :
    SideGood R ν c := by
  unfold sideOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hz : c.lo = 0 → c.ga = 0 := fun h0 ↦ by
    rw [h0] at h2
    exact Nat.eq_of_beq_eq_true h2
  refine ⟨memLines_sound h1, fun w s hc ↦ allCorners_sound hx h4 hc, hz, fun f hf0 hf1 ↦ ?_⟩
  have hltR : (c.lo : ℝ) / U < (c.hi : ℝ) / U := by gcongr
  have hthi := tborder (Nat.zero_lt_of_lt hlt) hhi (Nat.le_of_ble_eq_true h3)
  set l := (c.lo : ℝ) / U with hl
  set u := (c.hi : ℝ) / U with hu
  have hd : 0 < u - l := by linarith
  have hθ0 : 0 ≤ (f - l) / (u - l) := div_nonneg (by linarith) hd.le
  have hθ1 : (f - l) / (u - l) ≤ 1 := by rw [div_le_one hd]; linarith
  have hf : f = (1 - (f - l) / (u - l)) * l + (f - l) / (u - l) * u := by field_simp; ring
  refine ⟨(f - l) / (u - l), hθ0, hθ1, hf, ?_⟩
  generalize (f - l) / (u - l) = θ at *
  rcases Nat.eq_zero_or_pos c.lo with h0 | h0
  · have hg := hz h0
    rw [hg] at hthi ⊢
    have hl0 : l = 0 := by rw [hl, h0]; simp
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at hthi ⊢
    rw [hf, hl0]
    have := mul_le_mul_of_nonneg_left hthi hθ0
    have : 0 ≤ (1 - θ) * ((c.tlo : ℝ) / U) := mul_nonneg (by linarith) (by positivity)
    linarith
  · have hb : Nat.beq c.lo 0 = false := by
      rw [← Bool.not_eq_true]
      intro h; exact h0.ne' (Nat.eq_of_beq_eq_true h)
    rw [hb, Bool.cond_false] at h2
    have htlo := tborder h0 (hlt.le.trans hhi) (Nat.le_of_ble_eq_true h2)
    rw [← hl] at htlo
    have hl0 : 0 < l := by rw [hl]; positivity
    have hu0 : 0 < u := hl0.trans hltR
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 hl0) (mem_Ioi.2 hu0)
      (sub_nonneg.2 hθ1) hθ0 (by ring)
    simp only [smul_eq_mul] at hconc
    rw [← hf] at hconc
    have hg : 0 ≤ (c.ga : ℝ) / U := by positivity
    have k1 := mul_le_mul_of_nonneg_left hconc hg
    have k2 := mul_le_mul_of_nonneg_left htlo (sub_nonneg.2 hθ1)
    have k3 := mul_le_mul_of_nonneg_left hthi hθ0
    generalize (c.ga : ℝ) / U = γ at *
    generalize Real.log f = lf at *
    generalize Real.log l = ll at *
    generalize Real.log u = lu at *
    rw [hf]
    linarith

theorem sidesOk_sound {R : RowN} {ν : ℕ} (hx : R.x ≤ 1000000000000) {cs : List Side} {top : ℕ}
    (htop : top ≤ 1000000000000) (h : sidesOk R ν cs top = true) :
    (∀ c ∈ cs, SideGood R ν c) ∧ (0 < top → ∀ g : ℝ, 0 ≤ g → g ≤ (top : ℝ) / U →
      ∃ c ∈ cs, (c.lo : ℝ) / U ≤ g ∧ g ≤ (c.hi : ℝ) / U) := by
  induction cs generalizing top with
  | nil => exact ⟨by simp, fun h0 ↦ absurd (Nat.eq_of_beq_eq_true h) h0.ne'⟩
  | cons c t ih =>
    have h1 : sidesOk R ν (c :: t) top =
      (Nat.beq c.hi top && (Nat.blt c.lo c.hi && (sideOk R ν c && sidesOk R ν t c.lo))) := rfl
    rw [h1] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h2, h3, h4, h5⟩ := h
    have h2 := Nat.eq_of_beq_eq_true h2
    have h3 : c.lo < c.hi := Nat.le_of_ble_eq_true h3
    obtain ⟨i1, i2⟩ := ih (h3.le.trans (h2.le.trans htop)) h5
    refine ⟨?_, fun _ g hg0 hg1 ↦ ?_⟩
    · intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact sideOk_sound hx h4 h3 (h2.le.trans htop)
      · exact i1 c' hc'
    · rcases le_total ((c.lo : ℝ) / U) g with h6 | h6
      · exact ⟨c, List.mem_cons_self, h6, by rw [h2]; exact hg1⟩
      · rcases Nat.eq_zero_or_pos c.lo with h7 | h7
        · refine ⟨c, List.mem_cons_self, ?_, by rw [h2]; exact hg1⟩
          rw [h7]; simpa using hg0
        · obtain ⟨c', hc', h8⟩ := i2 h7 g hg0 h6
          exact ⟨c', List.mem_cons_of_mem _ hc', h8⟩

/-! ### Cells -/

/-- The interface of `Core.row_bound` for one vertex: `f = H_{aj}`, `p = D_{aj}`, `lg = ln (1/g)`. -/
def Bd (R : Mult Side) (κ ν x : ℝ) (N : Set Side) (c : Side) (f p lg V G : ℝ) : Prop :=
  ∀ w q' W s, 0 ≤ w → 0 ≤ q' → WB R κ N w q' W → SB R ν x c w s →
    V - q' * G ≤ W - w * f + (s + R.ga c * lg) * p

theorem borderOk_sound {W q w f T s A : ℕ} (h : borderOk W q w f T s A = true) :
    (W : ℝ) / U + (q : ℝ) / U * ((T : ℝ) / U + ((s : ℝ) / U - 10000)) - (w : ℝ) / U * ((f : ℝ) / U)
      ≤ (A : ℝ) / U - 10000 := by
  have h1 : 1000000000000 * (W + 10000000000000000) + q * (T + s) ≤
    1000000000000 * A + q * 10000000000000000 + w * f := Nat.le_of_ble_eq_true h
  have h2 : U * ((W : ℝ) + 10000000000000000) + q * (T + s) ≤
    U * A + q * 10000000000000000 + w * f := by exact_mod_cast h1
  have e1 : ((W : ℝ) / U + (q : ℝ) / U * ((T : ℝ) / U + ((s : ℝ) / U - 10000))
      - (w : ℝ) / U * ((f : ℝ) / U)) * U ^ 2
      = U * W + q * (T + s) - q * 10000000000000000 - w * f := by field_simp; ring
  have e2 : ((A : ℝ) / U - 10000) * U ^ 2 = U * A - U * 10000000000000000 := by field_simp; ring
  refine le_of_mul_le_mul_right ?_ (by norm_num : (0 : ℝ) < U ^ 2)
  rw [e1, e2]
  linarith

/-- `q₁ ≤ q ≤ q₂` in units, where `q₂ = 0` stands for `∞`. -/
def InI (q₁ q₂ : ℕ) (q : ℝ) : Prop := (q₁ : ℝ) / U ≤ q ∧ (q₂ ≠ 0 → q ≤ (q₂ : ℝ) / U)

theorem halfOk_sound {kw n : ℕ} {L : Lines} {w s₁ s₂ q₁ q₂ : ℕ} {o : Side} {s A : ℕ}
    (h : halfOk kw n L w s₁ s₂ q₁ q₂ o s A = true) {R : RowN} {ν : ℕ} (ho : SideGood R ν o)
    {X G f q : ℝ} (hG : 0 ≤ G) (hf0 : (o.lo : ℝ) / U ≤ f) (hf1 : f ≤ (o.hi : ℝ) / U)
    (hX : ∀ q' σ : ℕ, σ ≤ n →
      X - (q' : ℝ) / U * G ≤ (wBound kw L w q' σ : ℝ) / U - (w : ℝ) / U * f)
    (hq : InI q₁ q₂ q) :
    X - q * G + q * (f + (o.ga : ℝ) / U * -Real.log f + ((s : ℝ) / U - 10000))
      ≤ (A : ℝ) / U - 10000 := by
  obtain ⟨θ, hθ0, hθ1, hf, hT⟩ := ho.border f hf0 hf1
  have hθ1' : 0 ≤ 1 - θ := by linarith
  unfold halfOk at h
  beta_reduce at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨hs1, hs2, ⟨h1, h2⟩, h3⟩ := h
  have hs1 := Nat.le_of_ble_eq_true hs1
  have hs2 := Nat.le_of_ble_eq_true hs2
  -- one end of the interval of the `q`
  have key : ∀ q' σ : ℕ, σ ≤ n → borderOk (wBound kw L w q' σ) q' w o.lo o.tlo s A = true →
      borderOk (wBound kw L w q' σ) q' w o.hi o.thi s A = true →
      X - (q' : ℝ) / U * G + (q' : ℝ) / U * (f + (o.ga : ℝ) / U * -Real.log f
        + ((s : ℝ) / U - 10000)) ≤ (A : ℝ) / U - 10000 := by
    intro q' σ hσ b1 b2
    have k1 := mul_le_mul_of_nonneg_left (borderOk_sound b1) hθ1'
    have k2 := mul_le_mul_of_nonneg_left (borderOk_sound b2) hθ0
    have k3 := hX q' σ hσ
    have k4 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ (q' : ℝ) / U)
    have k5 : (w : ℝ) / U * f = (w : ℝ) / U * ((1 - θ) * ((o.lo : ℝ) / U) + θ * ((o.hi : ℝ) / U)) := by
      rw [← hf]
    linarith
  have e1 := key q₁ s₁ hs1 h1 h2
  cases h0 : Nat.beq q₂ 0 with
  | true =>
    rw [h0, Bool.cond_true, Bool.and_eq_true] at h3
    have h4 : o.tlo + s ≤ 10000000000000000 := Nat.le_of_ble_eq_true h3.1
    have h5 : o.thi + s ≤ 10000000000000000 := Nat.le_of_ble_eq_true h3.2
    have h4' : (o.tlo : ℝ) / U + ((s : ℝ) / U - 10000) ≤ 0 := by
      have : (o.tlo : ℝ) + s ≤ 10000000000000000 := by exact_mod_cast h4
      have h6 : ((o.tlo : ℝ) + s) / U ≤ 10000000000000000 / U := by gcongr
      rw [add_div] at h6
      norm_num at h6
      linarith
    have h5' : (o.thi : ℝ) / U + ((s : ℝ) / U - 10000) ≤ 0 := by
      have : (o.thi : ℝ) + s ≤ 10000000000000000 := by exact_mod_cast h5
      have h6 : ((o.thi : ℝ) + s) / U ≤ 10000000000000000 / U := by gcongr
      rw [add_div] at h6
      norm_num at h6
      linarith
    have k1 := mul_nonpos_of_nonneg_of_nonpos hθ1' h4'
    have k2 := mul_nonpos_of_nonneg_of_nonpos hθ0 h5'
    have k3 : f + (o.ga : ℝ) / U * -Real.log f + ((s : ℝ) / U - 10000) - G ≤ 0 := by linarith
    have k4 := mul_le_mul_of_nonpos_right hq.1 k3
    linarith
  | false =>
    rw [h0, Bool.cond_false, Bool.and_eq_true] at h3
    have e2 := key q₂ s₂ hs2 h3.1 h3.2
    have h4 : q₂ ≠ 0 := fun h ↦ by rw [h] at h0; exact absurd h0 (by decide)
    have h5 := hq.2 h4
    rcases le_total (f + (o.ga : ℝ) / U * -Real.log f + ((s : ℝ) / U - 10000) - G) 0 with k3 | k3
    · have k4 := mul_le_mul_of_nonpos_right hq.1 k3
      linarith
    · have k4 := mul_le_mul_of_nonneg_right h5 k3
      linarith

/-- What `rowDataOk` gives. -/
structure RowGood (R : RowN) (ν : ℕ) (κ : ℝ) : Prop where
  kw_pos : 0 < R.kw
  kw_le : (R.kw : ℝ) / U ≤ 2 * κ * R.mult.w
  sorted : R.lines.Sorted 0
  x_le : R.x ≤ 1000000000000
  sides : ∀ c ∈ R.sides, SideGood R ν c
  cover : ∀ g : ℝ, 0 ≤ g → g ≤ 1 → ∃ c ∈ R.sides, (c.lo : ℝ) / U ≤ g ∧ g ≤ (c.hi : ℝ) / U

theorem rowDataOk_sound {r ν : ℕ} {R : RowN} (h : rowDataOk r ν R = true) :
    RowGood R ν ((r : ℝ) / U * (65535 / 65536)) := by
  unfold rowDataOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h2 : R.kw * 65536 * 1000000000000 ≤ 2 * r * 65535 * R.w := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  obtain ⟨i1, i2⟩ := sidesOk_sound h3 le_rfl h5
  refine ⟨Nat.le_of_ble_eq_true h1, ?_, sortedLines_sound h4, h3, i1, fun g h6 h7 ↦ ?_⟩
  · have h2' : (R.kw : ℝ) * 65536 * U ≤ 2 * r * 65535 * R.w := by exact_mod_cast h2
    simp only [RowN.mult]
    rw [div_le_iff₀ (by norm_num)]
    have e : 2 * ((r : ℝ) / U * (65535 / 65536)) * ((R.w : ℝ) / U) * U
        = (2 * r * 65535 * R.w) / (65536 * U) := by field_simp
    rw [e, le_div_iff₀ (by norm_num)]
    linarith
  · exact i2 (by norm_num) g h6 (h7.trans (by norm_num))

/-- Soundness of `trOk`. -/
theorem trOk_sound {Ra Rb : RowN} {ν : ℕ} {κ : ℝ} (hA : RowGood Ra ν κ) (hB : RowGood Rb ν κ)
    {ca cb : Side} (hca : ca ∈ Ra.sides) (hcb : cb ∈ Rb.sides) {y : ℕ} {t : Tr} {p₁ p₂ q₁ q₂ : ℕ}
    (h : trOk Ra.kw Ra.n Rb.kw Rb.n Ra.lines Rb.lines ca cb y t p₁ p₂ q₁ q₂ = true)
    {f g p q Va Ga Vb Gb : ℝ} (hp : InI p₁ p₂ p) (hq : InI q₁ q₂ q)
    (hg0 : (ca.lo : ℝ) / U ≤ g) (hg1 : g ≤ (ca.hi : ℝ) / U)
    (hf0 : (cb.lo : ℝ) / U ≤ f) (hf1 : f ≤ (cb.hi : ℝ) / U) (hGa : 0 ≤ Ga) (hGb : 0 ≤ Gb)
    (ba : Bd Ra.mult κ ((ν : ℝ) / U) ((Ra.x : ℝ) / U) {c | c ∈ Ra.sides} ca f p (-Real.log g) Va Ga)
    (bb : Bd Rb.mult κ ((ν : ℝ) / U) ((Rb.x : ℝ) / U) {c | c ∈ Rb.sides} cb g q (-Real.log f) Vb Gb) :
    p * g + q * f + (Va - q * Ga) + (Vb - p * Gb) ≤ (y : ℝ) / U - 20000 := by
  induction t generalizing p₁ p₂ q₁ q₂ with
  | lf w w' s₁ s₂ s₁' s₂' sa sb A =>
    have h1 : trOk Ra.kw Ra.n Rb.kw Rb.n Ra.lines Rb.lines ca cb y
      (.lf w w' s₁ s₂ s₁' s₂' sa sb A) p₁ p₂ q₁ q₂ =
      (cornersOk w sa ca.crn && (cornersOk w' sb cb.crn && (Nat.ble A y &&
        (halfOk Ra.kw Ra.n Ra.lines w s₁ s₂ q₁ q₂ cb sb A &&
          halfOk Rb.kw Rb.n Rb.lines w' s₁' s₂' p₁ p₂ ca sa (y - A))))) := rfl
    rw [h1] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h2, h3, h4, h5, h6⟩ := h
    have h4 := Nat.le_of_ble_eq_true h4
    have sbA := (hA.sides ca hca).sb w sa h2
    have sbB := (hB.sides cb hcb).sb w' sb h3
    have k1 := halfOk_sound h5 (hB.sides cb hcb) (q := q)
      (X := Va - (((sa : ℝ) / U - 10000) + (ca.ga : ℝ) / U * -Real.log g) * p) hGa hf0 hf1
      (fun q' σ hσ ↦ by
        have := ba _ _ _ _ (by positivity) (by positivity)
          (wBound_sound (w := w) (q := q') hA.kw_le hA.kw_pos hA.sorted
            (fun c hc ↦ (hA.sides c hc).mem) hσ) sbA
        simp only [RowN.mult] at this
        linarith) hq
    have k2 := halfOk_sound h6 (hA.sides ca hca) (q := p)
      (X := Vb - (((sb : ℝ) / U - 10000) + (cb.ga : ℝ) / U * -Real.log f) * q) hGb hg0 hg1
      (fun q' σ hσ ↦ by
        have := bb _ _ _ _ (by positivity) (by positivity)
          (wBound_sound (w := w') (q := q') hB.kw_le hB.kw_pos hB.sorted
            (fun c hc ↦ (hB.sides c hc).mem) hσ) sbB
        simp only [RowN.mult] at this
        linarith) hp
    rw [Nat.cast_sub h4, sub_div] at k2
    linarith
  | sp m l r il ir =>
    have h1 : trOk Ra.kw Ra.n Rb.kw Rb.n Ra.lines Rb.lines ca cb y (.sp m l r) p₁ p₂ q₁ q₂ =
      (trOk Ra.kw Ra.n Rb.kw Rb.n Ra.lines Rb.lines ca cb y l p₁ m q₁ q₂ &&
        trOk Ra.kw Ra.n Rb.kw Rb.n Ra.lines Rb.lines ca cb y r m p₂ q₁ q₂) := rfl
    rw [h1, Bool.and_eq_true] at h
    rcases le_total p ((m : ℝ) / U) with h2 | h2
    · exact il h.1 ⟨hp.1, fun _ ↦ h2⟩ hq
    · exact ir h.2 ⟨h2, hp.2⟩ hq
  | sq m l r il ir =>
    have h1 : trOk Ra.kw Ra.n Rb.kw Rb.n Ra.lines Rb.lines ca cb y (.sq m l r) p₁ p₂ q₁ q₂ =
      (trOk Ra.kw Ra.n Rb.kw Rb.n Ra.lines Rb.lines ca cb y l p₁ p₂ q₁ m &&
        trOk Ra.kw Ra.n Rb.kw Rb.n Ra.lines Rb.lines ca cb y r p₁ p₂ m q₂) := rfl
    rw [h1, Bool.and_eq_true] at h
    rcases le_total q ((m : ℝ) / U) with h2 | h2
    · exact il h.1 hp ⟨hq.1, fun _ ↦ h2⟩
    · exact ir h.2 hp ⟨h2, hq.2⟩

theorem rowOk_sound {kwa na kwb nb : ℕ} {La Lb : Lines} {ca : Side} {y : ℕ} {cbs : List Side}
    {ts : List Tr} (h : rowOk kwa na kwb nb La Lb ca y cbs ts = true) {cb : Side} (hcb : cb ∈ cbs) :
    ∃ t, trOk kwa na kwb nb La Lb ca cb y t 0 0 0 0 = true := by
  induction cbs generalizing ts with
  | nil => simp at hcb
  | cons c cs ih =>
    cases ts with
    | nil => exact absurd h (by simp [rowOk])
    | cons t u =>
      have h1 : rowOk kwa na kwb nb La Lb ca y (c :: cs) (t :: u) =
        (trOk kwa na kwb nb La Lb ca c y t 0 0 0 0 && rowOk kwa na kwb nb La Lb ca y cs u) := rfl
      rw [h1, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hcb with rfl | hcb
      · exact ⟨t, h.1⟩
      · exact ih h.2 hcb

theorem cellsOk_sound {kwa na kwb nb : ℕ} {La Lb : Lines} {y : ℕ} {cbs cas : List Side}
    {ts : List (List Tr)} (h : cellsOk kwa na kwb nb La Lb y cbs cas ts = true) {ca cb : Side}
    (hca : ca ∈ cas) (hcb : cb ∈ cbs) :
    ∃ t, trOk kwa na kwb nb La Lb ca cb y t 0 0 0 0 = true := by
  induction cas generalizing ts with
  | nil => simp at hca
  | cons c cs ih =>
    cases ts with
    | nil => exact absurd h (by simp [cellsOk])
    | cons t u =>
      have h1 : cellsOk kwa na kwb nb La Lb y cbs (c :: cs) (t :: u) =
        (rowOk kwa na kwb nb La Lb c y cbs t && cellsOk kwa na kwb nb La Lb y cbs cs u) := rfl
      rw [h1, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hca with rfl | hca
      · exact rowOk_sound h.1 hcb
      · exact ih h.2 hca

end TriangleGame.GroupModel.Chk
