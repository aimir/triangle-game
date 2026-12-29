module

public import TriangleGame.GroupModel.Sound2

/-!
# Soundness of the checker, third part: the corners and the classes
-/

@[expose] public section

namespace TriangleGame.GroupModel.Chk

open Set Filter Topology

/-- The unit of the checker. -/
local notation "U" => (1000000000000 : ℝ)

/-- `K_i(t, A, ρ) ≤ s + 2ρw` for one point. -/
def Pt (R : Mult Side) (ν : ℝ) (c : Side) (w s t A ρ : ℝ) : Prop :=
  R.K ν c t A ρ ≤ s + 2 * ρ * w

/-- The points `(t, 0, ρ)` and `(t, t, ρ)`. -/
def Two (R : Mult Side) (ν : ℝ) (c : Side) (w s t ρ : ℝ) : Prop :=
  Pt R ν c w s t 0 ρ ∧ Pt R ν c w s t t ρ

/-- The admissible set is covered, if for every level `t` a lower bound for `ρ` is covered. -/
theorem SB_of_points {R : Mult Side} {ν x : ℝ} {c : Side} {w s : ℝ}
    (h1 : Pt R ν c w s 0 0 1) (h2 : Pt R ν c w s x 0 1) (h3 : Pt R ν c w s x x (1 - x))
    (h4 : ∀ t, 0 ≤ t → t ≤ x → ∃ r ≤ rlow t, Two R ν c w s t r) : SB R ν x c w s := by
  intro t A ρ ht htx hA hAt hρ hρA
  obtain ⟨r, hr, h5, h6⟩ := h4 t ht htx
  have hr := hr.trans hρ
  unfold Pt at h1 h2 h3 h5 h6
  unfold Mult.K at *
  -- the claim for the points `(t, 0, 1)`, `(t, t, 1 - t)`
  have k1 : -R.e - R.s * t + 2 * R.w * t + 2 * R.el c + 2 * ν * R.n ≤ s + 2 * w := by
    rcases le_total (2 * R.w - R.s) 0 with h | h
    · have := mul_le_mul_of_nonpos_left ht h; linarith
    · have := mul_le_mul_of_nonneg_left htx h; linarith
  have k2 : -R.e - R.s * t + 2 * R.el c + 2 * ν * R.n ≤ s + 2 * (1 - t) * w := by
    rcases le_total (2 * w - R.s) 0 with h | h
    · have := mul_le_mul_of_nonpos_left ht h; linarith
    · have := mul_le_mul_of_nonneg_left htx h; linarith
  -- the claim for `ρ = 1 - A`
  have k3 : -R.e - R.s * t + 2 * R.w * (t - A) + 2 * R.el c + 2 * ν * R.n ≤ s + 2 * (1 - A) * w := by
    rcases le_total (2 * w - 2 * R.w) 0 with h | h
    · have := mul_le_mul_of_nonpos_left hA h; linarith
    · have := mul_le_mul_of_nonneg_left hAt h; linarith
  -- the claim for `ρ = r`
  have k4 : -R.e - R.s * t + 2 * R.w * (t - A) - 2 * (1 - A - r) * R.al c + 2 * R.el c
      + 2 * ν * R.n ≤ s + 2 * r * w := by
    rcases le_total (2 * R.al c - 2 * R.w) 0 with h | h
    · have := mul_le_mul_of_nonpos_left hA h; linarith
    · have := mul_le_mul_of_nonneg_left hAt h; linarith
  rcases le_total (2 * R.al c - 2 * w) 0 with h | h
  · have := mul_le_mul_of_nonpos_left hr h; linarith
  · have := mul_le_mul_of_nonneg_left hρA h; linarith

/-- On a piece where a lower bound of `rlow` is linear, the ends suffice. -/
theorem Two.segment {R : Mult Side} {ν : ℝ} {c : Side} {w s u v ru rv : ℝ} (huv : u < v)
    (hu : Two R ν c w s u ru) (hv : Two R ν c w s v rv) {t : ℝ} (h0 : u ≤ t) (h1 : t ≤ v) :
    Two R ν c w s t ((ru * (v - t) + rv * (t - u)) / (v - u)) := by
  have hd : 0 < v - u := by linarith
  set θ := (t - u) / (v - u) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ1 : 0 ≤ 1 - θ := by
    rw [sub_nonneg, hθ, div_le_one hd]; linarith
  have e1 : (ru * (v - t) + rv * (t - u)) / (v - u) = (1 - θ) * ru + θ * rv := by
    rw [hθ]; field_simp; ring
  have e2 : t = (1 - θ) * u + θ * v := by
    rw [hθ]; field_simp; ring
  rw [e1]
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  unfold Two Pt Mult.K at *
  have a1 := mul_le_mul_of_nonneg_left hu1 hθ1
  have a2 := mul_le_mul_of_nonneg_left hu2 hθ1
  have a3 := mul_le_mul_of_nonneg_left hv1 hθ0
  have a4 := mul_le_mul_of_nonneg_left hv2 hθ0
  rw [e2]
  constructor <;> linarith

/-- The meaning of `cornersOk`. -/
def Crn.All (P : ℕ → ℕ → Prop) : Crn → Prop
  | .nil => True
  | .cons k r t => P k r ∧ t.All P

theorem cornersOk_sound {w s : ℕ} {c : Crn} (h : cornersOk w s c = true) :
    c.All fun k r ↦ k ≤ s + r * w / 1000000000000 := by
  induction c with
  | nil => trivial
  | cons k r t ih =>
    have h1 : cornersOk w s (.cons k r t) =
      (Nat.ble k (s + r * w / 1000000000000) && cornersOk w s t) := rfl
    rw [h1, Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1, ih h.2⟩

theorem domOk_sound {num den r : ℕ} {c : Crn} {P : ℕ → ℕ → Prop} (h : domOk num den r c = true)
    (hc : c.All P) : ∃ k r', P k r' ∧ num ≤ den + k * 1000000000000 ∧ r' ≤ r := by
  induction c with
  | nil => exact absurd h (by simp [domOk])
  | cons k r' t ih =>
    have h1 : domOk num den r (.cons k r' t) =
      ((Nat.ble num (den + k * 1000000000000) && Nat.ble r' r) || domOk num den r t) := rfl
    rw [h1, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    rcases h with h | h
    · exact ⟨k, r', hc.1, h.1, h.2⟩
    · exact ih h hc.2

/-- One dominated corner. -/
theorem corner_sound {num den r w s : ℕ} {c : Crn} (h : domOk num den r c = true)
    (hc : cornersOk w s c = true) {K ρ : ℝ} (hK : (K + 10000) * U ^ 2 ≤ (num : ℝ) - den)
    (hρ : (r : ℝ) ≤ 2 * ρ * U) : K ≤ ((s : ℝ) / U - 10000) + 2 * ρ * ((w : ℝ) / U) := by
  obtain ⟨k, r', h1, h2, h3⟩ := domOk_sound h (cornersOk_sound hc)
  have h2' : (num : ℝ) ≤ den + k * U := by exact_mod_cast h2
  have h3' : (r' : ℝ) ≤ r := by exact_mod_cast h3
  have h4 : (k : ℝ) ≤ s + r' * w / U := by
    have h5 : (k : ℝ) ≤ s + (r' * w / 1000000000000 : ℕ) := by exact_mod_cast h1
    have h6 := natDiv_le (r' * w) 1000000000000
    have h7 : ((r' * w / 1000000000000 : ℕ) : ℝ) ≤ (r' : ℝ) * w / U := by
      refine le_trans h6 (le_of_eq ?_)
      push_cast; ring
    linarith
  have h5 : (r' : ℝ) * w / U ≤ (2 * ρ * U) * w / U := by
    gcongr; linarith
  have h6 : (2 * ρ * U) * w / U = (2 * ρ * ((w : ℝ) / U)) * U := by field_simp
  have h7 : (K + 10000) * U ^ 2 ≤ (s + (2 * ρ * ((w : ℝ) / U)) * U) * U := by
    refine (hK.trans (by linarith : (num : ℝ) - den ≤ k * U)).trans ?_
    gcongr
    linarith
  have h8 : (K + 10000) * U ≤ s + (2 * ρ * ((w : ℝ) / U)) * U := by
    refine le_of_mul_le_mul_right ?_ (by norm_num : (0:ℝ) < U)
    linarith
  have h9 : (s : ℝ) = s / U * U := by field_simp
  rw [h9, ← add_mul] at h8
  have := le_of_mul_le_mul_right h8 (by norm_num : (0:ℝ) < U)
  linarith

section Row

variable {R : RowN} {ν : ℕ} {c : Side} {w s : ℕ}

theorem twoOk_sound {t ρ : ℕ} (h : twoOk R ν c t ρ = true) (hc : cornersOk w s c.crn = true) :
    Two R.mult ((ν : ℝ) / U) c ((w : ℝ) / U) ((s : ℝ) / U - 10000) ((t : ℝ) / U) ((ρ : ℝ) / U) := by
  unfold twoOk at h
  beta_reduce at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨corner_sound h1 hc (le_of_eq ?_) (le_of_eq ?_),
    corner_sound h2 hc (le_of_eq ?_) (le_of_eq ?_)⟩
  · simp only [Mult.K, RowN.mult, Nat.add_eq, Nat.mul_eq]
    push_cast; field_simp; ring
  · simp only [Nat.mul_eq]
    push_cast; field_simp
  · simp only [Mult.K, RowN.mult, Nat.add_eq, Nat.mul_eq]
    push_cast; field_simp; ring
  · simp only [Nat.mul_eq]
    push_cast; field_simp

/-- What a piece of the level axis gives. -/
theorem pieceOk_sound {u ru v rv : ℕ} (huv : u < v) (h : pieceOk R ν c u ru v rv = true)
    (hc : cornersOk w s c.crn = true)
    (hrlow : ∀ t : ℝ, (u : ℝ) / U ≤ t → t ≤ (v : ℝ) / U →
      (ru : ℝ) / U * ((v : ℝ) / U - t) + (rv : ℝ) / U * (t - (u : ℝ) / U)
        ≤ rlow t * ((v : ℝ) / U - (u : ℝ) / U))
    (hu : u ≤ R.x → Two R.mult ((ν : ℝ) / U) c ((w : ℝ) / U) ((s : ℝ) / U - 10000)
      ((u : ℝ) / U) ((ru : ℝ) / U)) :
    (∀ t : ℝ, (u : ℝ) / U ≤ t → t ≤ (v : ℝ) / U → t ≤ (R.x : ℝ) / U → ∃ r ≤ rlow t,
      Two R.mult ((ν : ℝ) / U) c ((w : ℝ) / U) ((s : ℝ) / U - 10000) t r) ∧
    (v ≤ R.x → Two R.mult ((ν : ℝ) / U) c ((w : ℝ) / U) ((s : ℝ) / U - 10000)
      ((v : ℝ) / U) ((rv : ℝ) / U)) := by
  have huv' : (u : ℝ) / U < (v : ℝ) / U := by gcongr
  unfold pieceOk at h
  cases h1 : Nat.ble R.x u with
  | true =>
    have h1 := Nat.le_of_ble_eq_true h1
    refine ⟨fun t ht1 ht2 ht3 ↦ ?_, fun h2 ↦ absurd (h2.trans h1) (not_le.2 huv)⟩
    have h2 : (R.x : ℝ) / U ≤ (u : ℝ) / U := by gcongr
    have h3 : t = (u : ℝ) / U := le_antisymm (ht3.trans h2) ht1
    have h4 : u = R.x := by
      refine le_antisymm ?_ h1
      have : (u : ℝ) / U ≤ (R.x : ℝ) / U := ht1.trans ht3
      have := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < U)).1 this
      exact_mod_cast this
    subst h3
    refine ⟨(ru : ℝ) / U, ?_, hu h4.le⟩
    have := hrlow _ le_rfl huv'.le
    rw [sub_self, mul_zero, add_zero] at this
    exact le_of_mul_le_mul_right this (by linarith)
  | false =>
    rw [h1, Bool.cond_false] at h
    have h1 : u < R.x := by
      rw [← Bool.not_eq_true, Nat.ble_eq, not_le] at h1; exact h1
    cases h2 : Nat.ble v R.x with
    | true =>
      rw [h2, Bool.cond_true] at h
      have h3 := twoOk_sound h hc
      refine ⟨fun t ht1 ht2 _ ↦ ⟨_, ?_, (hu h1.le).segment huv' h3 ht1 ht2⟩, fun _ ↦ h3⟩
      rw [div_le_iff₀ (by linarith)]
      exact hrlow t ht1 ht2
    | false =>
      rw [h2, Bool.cond_false] at h
      have h2 : R.x < v := by
        rw [← Bool.not_eq_true, Nat.ble_eq, not_le] at h2; exact h2
      refine ⟨fun t ht1 _ ht3 ↦ ?_, fun h3 ↦ absurd h3 (not_le.2 h2)⟩
      have h3 := twoOk_sound h hc
      have hux : (u : ℝ) / U < (R.x : ℝ) / U := by gcongr
      have hxv : (R.x : ℝ) / U < (v : ℝ) / U := by gcongr
      refine ⟨_, ?_, (hu h1.le).segment hux h3 ht1 ht3⟩
      -- the value at `x` is rounded down
      set X := (Nat.div (Nat.add (Nat.mul ru (Nat.sub v R.x)) (Nat.mul rv (Nat.sub R.x u)))
        (Nat.sub v u)) with hX
      have h4 : (X : ℝ) / U ≤ ((ru : ℝ) / U * ((v : ℝ) / U - (R.x : ℝ) / U)
          + (rv : ℝ) / U * ((R.x : ℝ) / U - (u : ℝ) / U)) / ((v : ℝ) / U - (u : ℝ) / U) := by
        have h5 := natDiv_le (ru * (v - R.x) + rv * (R.x - u)) (v - u)
        have h6 : (X : ℝ) ≤ ((ru : ℝ) * (v - R.x) + rv * (R.x - u)) / (v - u) := by
          refine le_trans h5 (le_of_eq ?_)
          push_cast [Nat.cast_sub h2.le, Nat.cast_sub h1.le, Nat.cast_sub huv.le]
          ring
        have h7 : (v : ℝ) - u ≠ 0 := by
          have : (u : ℝ) < v := by exact_mod_cast huv
          linarith
        refine le_trans (div_le_div_of_nonneg_right h6 (by norm_num)) (le_of_eq ?_)
        field_simp
      have h8 := hrlow t ht1 (ht3.trans hxv.le)
      generalize (X : ℝ) / U = X' at *
      generalize (u : ℝ) / U = u' at *
      generalize (v : ℝ) / U = v' at *
      generalize (R.x : ℝ) / U = x' at *
      generalize (ru : ℝ) / U = ru' at *
      generalize (rv : ℝ) / U = rv' at *
      rw [div_le_iff₀ (by linarith)]
      rw [le_div_iff₀ (by linarith)] at h4
      have h9 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 ht1)
      have h10 := mul_le_mul_of_nonneg_right h8 (sub_nonneg.2 hux.le)
      have h11 : 0 < v' - u' := by linarith
      refine le_of_mul_le_mul_right ?_ h11
      linarith

end Row

/-! ### `rlow` on the pieces between its knots -/

theorem rlow_left {t : ℝ} (h : t ≤ 1 / 2) : rlow t = eta t := by
  rw [rlow, min_eq_left (by linarith)]

theorem rlow_right {t : ℝ} (h : 1 / 2 ≤ t) : rlow t = eta (1 - t) := by
  rw [rlow, min_eq_right (by linarith)]

theorem eta_p1 {e : ℝ} (h1 : e ≤ 0.01) : eta e = 0.36 * e := eta_of_le h1

theorem eta_p2 {e : ℝ} (h0 : 0.01 ≤ e) (h1 : e ≤ 0.05) : eta e = 0.0036 + 0.4975 * (e - 0.01) := by
  unfold eta; split_ifs <;> linarith

theorem eta_p3 {e : ℝ} (h0 : 0.05 ≤ e) (h1 : e ≤ 0.1) : eta e = 0.0235 + 0.53 * (e - 0.05) := by
  unfold eta; split_ifs <;> linarith

theorem eta_p4 {e : ℝ} (h0 : 0.1 ≤ e) (h1 : e ≤ 0.15) : eta e = 0.05 + 0.4 * (e - 0.1) := by
  unfold eta; split_ifs <;> linarith

theorem eta_p5 {e : ℝ} (h0 : 0.15 ≤ e) (h1 : e ≤ 0.2) : eta e = 0.07 + 0.3 * (e - 0.15) := by
  unfold eta; split_ifs <;> linarith

theorem eta_p6 {e : ℝ} (h0 : 0.2 ≤ e) : eta e = 0.085 := by
  unfold eta; split_ifs <;> linarith

/-- Soundness of `allCorners`. -/
theorem allCorners_sound {R : RowN} {ν : ℕ} {c : Side} {w s : ℕ} (hx : R.x ≤ 1000000000000)
    (h : allCorners R ν c = true) (hc : cornersOk w s c.crn = true) :
    SB R.mult ((ν : ℝ) / U) ((R.x : ℝ) / U) c ((w : ℝ) / U) ((s : ℝ) / U - 10000) := by
  unfold allCorners at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨c1, c2, c3, t0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := h
  have q0 := twoOk_sound t0 hc
  have hxU : ((Nat.sub 1000000000000 R.x : ℕ) : ℝ) = U - R.x := by
    have := Nat.cast_sub (R := ℝ) hx
    push_cast at this
    exact this
  obtain ⟨g1, q1⟩ := pieceOk_sound (by norm_num) p1 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢; rw [rlow_left (by linarith), eta_p1 (by linarith)]; linarith) fun _ ↦ q0
  obtain ⟨g2, q2⟩ := pieceOk_sound (by norm_num) p2 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢; rw [rlow_left (by linarith), eta_p2 (by linarith) (by linarith)]
    linarith) q1
  obtain ⟨g3, q3⟩ := pieceOk_sound (by norm_num) p3 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢; rw [rlow_left (by linarith), eta_p3 (by linarith) (by linarith)]
    linarith) q2
  obtain ⟨g4, q4⟩ := pieceOk_sound (by norm_num) p4 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢; rw [rlow_left (by linarith), eta_p4 (by linarith) (by linarith)]
    linarith) q3
  obtain ⟨g5, q5⟩ := pieceOk_sound (by norm_num) p5 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢; rw [rlow_left (by linarith), eta_p5 (by linarith) (by linarith)]
    linarith) q4
  obtain ⟨g6, q6⟩ := pieceOk_sound (by norm_num) p6 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢
    rcases le_total t (1 / 2) with h2 | h2
    · rw [rlow_left h2, eta_p6 (by linarith)]; linarith
    · rw [rlow_right h2, eta_p6 (by linarith)]; linarith) q5
  obtain ⟨g7, q7⟩ := pieceOk_sound (by norm_num) p7 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢; rw [rlow_right (by linarith), eta_p5 (by linarith) (by linarith)]
    linarith) q6
  obtain ⟨g8, q8⟩ := pieceOk_sound (by norm_num) p8 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢; rw [rlow_right (by linarith), eta_p4 (by linarith) (by linarith)]
    linarith) q7
  obtain ⟨g9, q9⟩ := pieceOk_sound (by norm_num) p9 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢; rw [rlow_right (by linarith), eta_p3 (by linarith) (by linarith)]
    linarith) q8
  obtain ⟨g10, q10⟩ := pieceOk_sound (by norm_num) p10 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢; rw [rlow_right (by linarith), eta_p2 (by linarith) (by linarith)]
    linarith) q9
  obtain ⟨g11, -⟩ := pieceOk_sound (by norm_num) p11 hc (fun t h0 h1 ↦ by
    norm_num at h0 h1 ⊢; rw [rlow_right (by linarith), eta_p1 (by linarith)]
    linarith) q10
  refine SB_of_points (corner_sound c2 hc (le_of_eq ?_) (le_of_eq ?_))
    (corner_sound c1 hc (le_of_eq ?_) (le_of_eq ?_))
    (corner_sound c3 hc (le_of_eq ?_) (le_of_eq ?_)) fun t h0 h1 ↦ ?_
  · simp only [Mult.K, RowN.mult, Nat.add_eq, Nat.mul_eq]
    push_cast; field_simp; ring
  · norm_num
  · simp only [Mult.K, RowN.mult, Nat.add_eq, Nat.mul_eq]
    push_cast; field_simp; ring
  · norm_num
  · simp only [Mult.K, RowN.mult, Nat.add_eq, Nat.mul_eq]
    push_cast; field_simp; ring
  · have h3 : ((Nat.mul 2 (Nat.sub 1000000000000 R.x) : ℕ) : ℝ)
        = 2 * ((Nat.sub 1000000000000 R.x : ℕ) : ℝ) := by
      simp only [Nat.mul_eq]; push_cast; ring
    rw [h3, hxU]
    field_simp
  · have h2 : t ≤ 1 := by
      refine h1.trans ?_
      rw [div_le_one (by norm_num)]
      exact_mod_cast hx
    norm_num at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 h1
    rcases le_total t (1 / 100) with k | k
    · exact g1 t h0 k h1
    rcases le_total t (1 / 20) with k' | k
    · exact g2 t k k' h1
    rcases le_total t (1 / 10) with k' | k
    · exact g3 t k k' h1
    rcases le_total t (3 / 20) with k' | k
    · exact g4 t k k' h1
    rcases le_total t (1 / 5) with k' | k
    · exact g5 t k k' h1
    rcases le_total t (4 / 5) with k' | k
    · exact g6 t k k' h1
    rcases le_total t (17 / 20) with k' | k
    · exact g7 t k k' h1
    rcases le_total t (9 / 10) with k' | k
    · exact g8 t k k' h1
    rcases le_total t (19 / 20) with k' | k
    · exact g9 t k k' h1
    rcases le_total t (99 / 100) with k' | k
    · exact g10 t k k' h1
    · exact g11 t k h2 h1

end TriangleGame.GroupModel.Chk
