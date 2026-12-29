module

public import TriangleGame.Row.Kind

/-!
# The conditions on the multipliers, and the checker for `cover`

Two small programs with rational numbers and their soundness: the conditions (`A:cond`), and the subdivision of the
square of the levels `(x, y)` in part (b) of Proposition `A:cert`.
-/

@[expose] public section

namespace TriangleGame.Row

namespace Cert

theorem sqrt6_lt : √6 < 24494898 / 10000000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem lt_sqrt6 : 24494897 / 10000000 < √6 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem inv_sqrt6_le : 1 / √6 ≤ 40824830 / 100000000 := by
  rw [div_le_iff₀ (by positivity)]; linarith [lt_sqrt6]

theorem le_inv_sqrt6 : 40824828 / 100000000 ≤ 1 / √6 := by
  rw [le_div_iff₀ (by positivity)]; linarith [sqrt6_lt]

/-! ### The conditions -/

/-- The conditions `A:cond`, with a rational upper bound for `1 / √6`. -/
def condOk (s : Side) : Bool :=
  decide (0 ≤ s.om ∧ 0 < s.al1 ∧ 0 ≤ s.ga ∧ 0 ≤ s.l ∧ 0 < s.z ∧ s.al ≤ s.K ∧
    s.al1 ≤ s.al - s.om - s.l * (40824830 / 100000000) ∧
    (s.K - s.al) / 2 ≤ s.al - s.om - s.l * (40824830 / 100000000) ∧ s.ga + 2 * s.al1 ≤ 1)

theorem condOk_sound {s : Side} (h : condOk s = true) : s.Cond := by
  simp only [condOk, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have h4' : (0 : ℝ) ≤ s.l := by exact_mod_cast h4
  have e : (s.al : ℝ) - s.om - s.l * (40824830 / 100000000) ≤ s.sg := by
    unfold Side.sg
    have := mul_le_mul_of_nonneg_left inv_sqrt6_le h4'
    rw [mul_one_div] at this
    linarith
  have h7' := (Rat.cast_le (K := ℝ)).2 h7
  have h8' := (Rat.cast_le (K := ℝ)).2 h8
  push_cast at h7' h8'
  exact ⟨h1, h2, h3, h4, h5, h6, h7'.trans e, h8'.trans e, h9⟩

/-! ### The functions `Φ` and `h` on an interval -/

/-- Upper bound for `Φ(x)`. -/
def phiUp (s : Side) (x : ℚ) : ℚ :=
  x - s.al * (2 * x - x ^ 2) + s.l * (2 * x - x ^ 2 * (40824828 / 100000000)) - (s.K - s.al) * (x ^ 2 / 2 - x ^ 3 / 3)

theorem Phi_le_phiUp {s : Side} (hs : s.Cond) (x : ℚ) : s.Phi x ≤ phiUp s x := by
  have h1 : (0 : ℝ) ≤ s.l := by exact_mod_cast hs.l_nonneg
  have h2 := mul_le_mul_of_nonneg_left le_inv_sqrt6 (mul_nonneg h1 (sq_nonneg (x : ℝ)))
  have h3 : (s.l : ℝ) * (2 * x - x ^ 2 / √6) = s.l * (2 * x) - s.l * x ^ 2 * (1 / √6) := by ring
  unfold Side.Phi phiUp
  push_cast
  rw [h3]
  linarith

/-- `Φ` is convex on `[0, 1]`, so its maximum on an interval is at an end. -/
theorem Phi_le {s : Side} (hs : s.Cond) {x a b : ℝ} (ha : 0 ≤ a) (h1 : a ≤ x) (h2 : x ≤ b) :
    s.Phi x ≤ max (s.Phi a) (s.Phi b) := by
  have hk' : (s.al : ℝ) ≤ s.K := by exact_mod_cast hs.K_ge
  have hk : (0 : ℝ) ≤ (s.K - s.al) / 3 := by linarith
  have ho : (0 : ℝ) ≤ s.om := by exact_mod_cast hs.om_nonneg
  have h3 := hs.sg_ge'
  unfold Side.sg at h3
  rcases (h1.trans h2).eq_or_lt with h | h
  · have : x = a := le_antisymm (h ▸ h2) h1
    exact this ▸ le_max_left _ _
  have e : (b - x) * (s.Phi a - s.Phi x) + (x - a) * (s.Phi b - s.Phi x) =
      (x - a) * (b - x) * (b - a) * (s.al - s.l / √6 - (s.K - s.al) / 2 + (s.K - s.al) / 3 * (a + b + x)) := by
    unfold Side.Phi; ring
  have h4 : 0 ≤ (b - x) * (s.Phi a - s.Phi x) + (x - a) * (s.Phi b - s.Phi x) := by
    rw [e]
    have h5 : 0 ≤ (s.K - s.al) / 3 * (a + b + x) := mul_nonneg hk (by linarith)
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_ <;> linarith
  by_contra h6
  rw [not_le, max_lt_iff] at h6
  rcases h1.eq_or_lt with h7 | h7
  · rw [h7] at h6; exact lt_irrefl _ h6.1
  · nlinarith [mul_pos (sub_pos.2 h7) (sub_pos.2 h6.2), mul_nonneg (sub_nonneg.2 h2) (sub_pos.2 h6.1).le]

/-- Upper bound for `Φ` on `[a, b]`. -/
def phiMax (s : Side) (a b : ℚ) : ℚ := max (phiUp s a) (phiUp s b)

theorem Phi_le_phiMax {s : Side} (hs : s.Cond) {x : ℝ} {a b : ℚ} (ha : (0 : ℝ) ≤ a) (h1 : a ≤ x) (h2 : x ≤ b) :
    s.Phi x ≤ phiMax s a b := by
  unfold phiMax
  rw [Rat.cast_max]
  exact (Phi_le hs ha h1 h2).trans (max_le_max (Phi_le_phiUp hs a) (Phi_le_phiUp hs b))

/-- Upper bound for `h` on `[a, b]`. -/
def hMax (a b : ℚ) : ℚ :=
  if b ≤ 1 / 2 then b * (1 - b) / 2 else if 1 / 2 ≤ a then a * (1 - a) / 2 else 1 / 8

theorem hfun_le {x : ℝ} {a b : ℚ} (h1 : a ≤ x) (h2 : x ≤ b) : hfun x ≤ hMax a b := by
  unfold hfun hMax
  split_ifs with h3 h4
  · have h3' := (Rat.cast_le (K := ℝ)).2 h3
    push_cast at h3' ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (show (0 : ℝ) ≤ 1 - x - b by linarith)]
  · have h4' := (Rat.cast_le (K := ℝ)).2 h4
    push_cast at h4' ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ x + a - 1 by linarith)]
  · push_cast
    nlinarith [sq_nonneg (x - 1 / 2)]

/-! ### The subdivision -/

/-- A subdivision of a square into squares. A leaf contains the number of the bound that works on the whole square:
0 if the square is outside `y ≤ x`, 1 for Lemma `A:cor`, 2 for `x + y`, 3 for `√6 (2 - x - y)`, `4 + i` for line `i`. -/
inductive Sq
  | lf (k : ℕ) : Sq
  | nd (a b c d : Sq) : Sq

/-- The check of the square `[x, x + e] × [y, y + e]`. -/
def Sq.ok : Sq → ℚ → ℚ → ℚ → Bool
  | .lf 0, x, y, e => decide (x + e < y)
  | .lf 1, x, y, e => decide ((1 - x ≤ 1 / 100 ∧ y + e ≤ 1 / 100) ∨ (y + e ≤ 9 / 10 ∧ 1 - x ≤ y / 10))
  | .lf 2, x, y, e => decide (x + e + (y + e) + max (hMax x (x + e)) (hMax y (y + e)) ≤ 99999 / 100000)
  | .lf 3, x, y, e =>
      decide (24494898 / 10000000 * (2 - x - y) + max (hMax x (x + e)) (hMax y (y + e)) ≤ 99999 / 100000)
  | .lf (k + 4), x, y, e =>
      match table[k]? with
      | none => false
      | some L => decide (L.y0 + phiMax L.a x (x + e) + phiMax L.b y (y + e) + max (hMax x (x + e)) (hMax y (y + e))
          ≤ 99999 / 100000)
  | .nd a b c d, x, y, e =>
      a.ok x y (e / 2) && b.ok (x + e / 2) y (e / 2) && c.ok x (y + e / 2) (e / 2) && d.ok (x + e / 2) (y + e / 2) (e / 2)

/-- The claim of `cover` at one point. -/
def Covered (x y : ℝ) : Prop :=
  Corner x y ∨ x + y ≤ 1 - max (hfun x) (hfun y) - 1 / 100000 ∨
    √6 * (2 - x - y) ≤ 1 - max (hfun x) (hfun y) - 1 / 100000 ∨
    ∃ L ∈ table, L.y0 + L.a.Phi x + L.b.Phi y ≤ 1 - max (hfun x) (hfun y) - 1 / 100000

theorem Sq.sound (hT : ∀ L ∈ table, L.a.Cond ∧ L.b.Cond) (T : Sq) : ∀ {u v e : ℚ}, T.ok u v e = true →
    ∀ {x y : ℝ}, (0 : ℝ) ≤ u → (0 : ℝ) ≤ v → u ≤ x → x ≤ (u + e : ℚ) → v ≤ y → y ≤ (v + e : ℚ) → y ≤ x → x ≤ 1 →
      Covered x y := by
  induction T with
  | lf k =>
    intro u v e h x y hu hv h1 h2 h3 h4 hxy hx1
    have hh : max (hfun x) (hfun y) ≤ (max (hMax u (u + e)) (hMax v (v + e)) : ℚ) := by
      rw [Rat.cast_max]; exact max_le_max (hfun_le h1 h2) (hfun_le h3 h4)
    match k with
    | 0 =>
      simp only [Sq.ok, decide_eq_true_eq] at h
      have : ((u + e : ℚ) : ℝ) < v := by exact_mod_cast h
      linarith
    | 1 =>
      simp only [Sq.ok, decide_eq_true_eq] at h
      refine .inl ?_
      rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · have h5' : ((1 - u : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast h5
        have h6' : ((v + e : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast h6
        push_cast at h5' h6' h4
        exact .inl ⟨by linarith, by linarith⟩
      · have h5' : ((v + e : ℚ) : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := by exact_mod_cast h5
        have h6' : ((1 - u : ℚ) : ℝ) ≤ ((v / 10 : ℚ) : ℝ) := by exact_mod_cast h6
        push_cast at h5' h6' h4
        exact .inr ⟨by linarith, by linarith⟩
    | 2 =>
      simp only [Sq.ok, decide_eq_true_eq] at h
      have h' : ((u + e + (v + e) + max (hMax u (u + e)) (hMax v (v + e)) : ℚ) : ℝ) ≤ ((99999 / 100000 : ℚ) : ℝ) := by
        exact_mod_cast h
      rw [Rat.cast_add, Rat.cast_add] at h'
      norm_num at h'
      refine .inr (.inl ?_)
      push_cast at h2 h4 hh
      linarith
    | 3 =>
      simp only [Sq.ok, decide_eq_true_eq] at h
      have h' : ((24494898 / 10000000 * (2 - u - v) + max (hMax u (u + e)) (hMax v (v + e)) : ℚ) : ℝ) ≤
          ((99999 / 100000 : ℚ) : ℝ) := by exact_mod_cast h
      refine .inr (.inr (.inl ?_))
      have h5 : √6 * (2 - x - y) ≤ 24494898 / 10000000 * (2 - u - v) := by
        have := mul_le_mul_of_nonneg_right sqrt6_lt.le (show (0 : ℝ) ≤ 2 - x - y by linarith)
        linarith
      push_cast at h' hh
      linarith
    | k + 4 =>
      simp only [Sq.ok] at h
      split at h
      · simp at h
      · next L hL =>
        rw [decide_eq_true_eq] at h
        have hm : L ∈ table := List.mem_of_getElem? hL
        have h' : ((L.y0 + phiMax L.a u (u + e) + phiMax L.b v (v + e) + max (hMax u (u + e)) (hMax v (v + e)) : ℚ) : ℝ)
          ≤ ((99999 / 100000 : ℚ) : ℝ) := by exact_mod_cast h
        have h5 := Phi_le_phiMax (hT L hm).1 hu h1 h2
        have h6 := Phi_le_phiMax (hT L hm).2 hv h3 h4
        refine .inr (.inr (.inr ⟨L, hm, ?_⟩))
        push_cast at h' hh
        linarith
  | nd a b c d ia ib ic id =>
    intro u v e h x y hu hv h1 h2 h3 h4 hxy hx1
    simp only [Sq.ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
    have he : (0 : ℝ) ≤ ((e / 2 : ℚ) : ℝ) := by push_cast at h2 ⊢; linarith
    have e1 : u + e / 2 + e / 2 = u + e := by ring
    have e2 : v + e / 2 + e / 2 = v + e := by ring
    have hu' : (0 : ℝ) ≤ (u + e / 2 : ℚ) := by rw [Rat.cast_add]; linarith
    have hv' : (0 : ℝ) ≤ (v + e / 2 : ℚ) := by rw [Rat.cast_add]; linarith
    rcases le_total x ((u + e / 2 : ℚ) : ℝ) with hx | hx <;> rcases le_total y ((v + e / 2 : ℚ) : ℝ) with hy | hy
    · exact ia ha hu hv h1 hx h3 hy hxy hx1
    · exact ic hc hu hv' h1 hx hy (e2 ▸ h4) hxy hx1
    · exact ib hb hu' hv hx (e1 ▸ h2) h3 hy hxy hx1
    · exact id hd hu' hv' hx (e1 ▸ h2) hy (e2 ▸ h4) hxy hx1

end Cert

open Cert in
/-- The multipliers satisfy `A:cond`. -/
theorem cond_table : ∀ L ∈ table, L.a.Cond ∧ L.b.Cond := by
  have h : (table.all fun L ↦ condOk L.a && condOk L.b) = true := by decide +kernel
  intro L hL
  have := List.all_eq_true.1 h L hL
  rw [Bool.and_eq_true] at this
  exact ⟨condOk_sound this.1, condOk_sound this.2⟩

end TriangleGame.Row
