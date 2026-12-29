module

public import TriangleGame.Board.System

/-!
# From approximate rows to rows: the changed table and its estimates

The space is `Option κ`. The point `some K` has the weight `(2 / b) m K`, the point `none` (called `o` in the text)
the weight `1 - 2 / b`. The states of the rows are `DD` and `HH`, or `GG` where (R3) or (R4) asks for less.
The numbers `ν`, `θ` are `μ₂`, `μ₃` of the text, so `μ = ν ^ 4`, and `q` is the `κ` of the text: `β = (1 + q) b`.
-/

@[expose] public section

open Finset

namespace TriangleGame.Rep

variable {κ : Type} [Fintype κ] (s : Sys κ) (b ν θ : ℝ)

/-- The weights of the space `Ω`. -/
noncomputable def wt : Option κ → ℝ
  | none => 1 - 2 / b
  | some K => 2 / b * s.m K

/-- The set `B_a` of bad partners. -/
def Bad (a : Option κ) (K : κ) : Prop := ν ^ 2 < s.ehat (some K) ∨ ν < s.e a K

open Classical in
/-- The densities of the plays in the row. -/
noncomputable def DD (a : Option κ) (i : ℕ) : Option κ → ℝ
  | none => 0
  | some Z => if Bad s ν a Z then 0 else b / 2 * s.Dle a Z i

open Classical in
/-- The densities of the open pairs in the row. -/
noncomputable def HH (a : Option κ) (i : ℕ) : Option κ → ℝ
  | none => 1
  | some Z => if Bad s ν a Z then 0 else max (s.H a Z i - θ) 0

open Classical in
/-- The densities of the open pairs for a partner; they are smaller because of (R3) and (R4). -/
noncomputable def GG (a : Option κ) (i : ℕ) : Option κ → ℝ
  | none => 1
  | some Z => if Bad s ν a Z then 0 else max (s.H a Z i - θ - s.e' a i Z) 0

/-- The assumptions that are used in the construction of the rows. -/
structure Hyp (h hb : ℝ → ℝ) (β C₀ η ζ q ε : ℝ) : Prop where
  ok : s.Ok β C₀ η hb (ν ^ 4)
  hN : 1 ≤ s.N
  hb2 : 2 < b
  hq : 0 < q
  hβ : β = (1 + q) * b
  hC : 0 < C₀
  hη : 0 < η
  hν : 0 < ν
  hν1 : ν ≤ 1
  hθ : θ = (2 + 2 / q) * ν
  hθ1 : θ ≤ 1
  herr : (C₀ + 2) / s.R + C₀ * (4 * ν + θ + ν ^ 2) ≤ ε
  hε : 2 * ε ≤ η * (q / 2)
  hζ0 : 0 ≤ ζ
  hζ : ζ ^ 2 = 1 - 2 / b
  hbh : ∀ x, 0 ≤ x → x ≤ 1 - ζ → hb x = h x
  hblip : ∀ x y, 0 ≤ x → 0 ≤ y → |hb x - hb y| ≤ |x - y|
  hb0 : ∀ x, 0 ≤ x → 0 ≤ hb x

namespace Hyp

variable {s b ν θ} {h hb : ℝ → ℝ} {β C₀ η ζ q ε : ℝ} (P : Hyp s b ν θ h hb β C₀ η ζ q ε)

include P

theorem b_pos : 0 < b := by linarith [P.hb2]

theorem θ_pos : 0 < θ := by
  rw [P.hθ]; have := P.hq; have := P.hν; positivity

theorem wt_pos : ∀ ω, 0 < wt s b ω
  | none => by
    have := (div_lt_one P.b_pos).2 P.hb2
    simp only [wt]; linarith
  | some K => mul_pos (div_pos two_pos P.b_pos) (P.ok.m_pos K)

theorem sum_wt : ∑ ω, wt s b ω = 1 := by
  rw [Fintype.sum_option]
  simp only [wt]
  rw [← mul_sum, P.ok.sum_m]; ring

omit P in
theorem ip_option (u v : Option κ → ℝ) : ip (wt s b) u v =
    (1 - 2 / b) * (u none * v none) + ∑ K, 2 / b * s.m K * (u (some K) * v (some K)) := by
  simp only [ip, Fintype.sum_option, wt]

theorem Dle_nonneg (a : Option κ) (K : κ) (i : ℕ) : 0 ≤ s.Dle a K i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => P.ok.D_nonneg _ _ _ _

theorem Dle_mono (a : Option κ) (K : κ) : Monotone (s.Dle a K) := fun _ _ hij =>
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hij) fun _ _ _ =>
    sum_nonneg fun _ _ => P.ok.D_nonneg _ _ _ _

theorem Dle_le (a : Option κ) (K : κ) {i : ℕ} (hi : i ≤ s.N) : s.Dle a K i ≤ C₀ :=
  (P.Dle_mono a K hi).trans (P.ok.D_le a K)

theorem DD_nonneg (a : Option κ) (i : ℕ) : ∀ ω, 0 ≤ DD s b ν a i ω
  | none => le_rfl
  | some Z => by
    simp only [DD]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by linarith [P.b_pos]) (P.Dle_nonneg a Z i)

theorem DD_mono (a : Option κ) (ω : Option κ) : Monotone fun i => DD s b ν a i ω := by
  intro i j hij
  rcases ω with _ | Z
  · exact le_rfl
  · simp only [DD]
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (P.Dle_mono a Z hij) (by linarith [P.b_pos])

theorem DD_le (a : Option κ) {i : ℕ} (hi : i ≤ s.N) : ∀ ω, DD s b ν a i ω ≤ b / 2 * C₀
  | none => mul_nonneg (by linarith [P.b_pos]) P.hC.le
  | some Z => by
    simp only [DD]
    split_ifs
    · exact mul_nonneg (by linarith [P.b_pos]) P.hC.le
    · exact mul_le_mul_of_nonneg_left (P.Dle_le a Z hi) (by linarith [P.b_pos])

omit [Fintype κ] P in
theorem HH_nonneg (a : Option κ) (i : ℕ) : ∀ ω, 0 ≤ HH s ν θ a i ω
  | none => zero_le_one
  | some Z => by simp only [HH]; split_ifs <;> simp

theorem HH_le_one (a : Option κ) (i : ℕ) : ∀ ω, HH s ν θ a i ω ≤ 1
  | none => le_rfl
  | some Z => by
    simp only [HH]
    split_ifs
    · exact zero_le_one
    · exact max_le (by linarith [P.ok.H_le_one a Z i, P.θ_pos]) zero_le_one

theorem HH_anti (a : Option κ) (ω : Option κ) : Antitone fun i => HH s ν θ a i ω := by
  intro i j hij
  rcases ω with _ | Z
  · exact le_rfl
  · simp only [HH]
    split_ifs
    · exact le_rfl
    · exact max_le_max (by linarith [P.ok.H_anti a Z hij]) le_rfl

theorem HH_le (a : Option κ) (i : ℕ) (Z : κ) : HH s ν θ a i (some Z) ≤ s.H a Z i := by
  simp only [HH]
  split_ifs
  · exact P.ok.H_nonneg _ _ _
  · exact max_le (by linarith [P.θ_pos]) (P.ok.H_nonneg _ _ _)

omit [Fintype κ] P in
theorem GG_nonneg (a : Option κ) (i : ℕ) : ∀ ω, 0 ≤ GG s ν θ a i ω
  | none => zero_le_one
  | some Z => by simp only [GG]; split_ifs <;> simp

theorem GG_le_HH (a : Option κ) (i : ℕ) : ∀ ω, GG s ν θ a i ω ≤ HH s ν θ a i ω
  | none => le_rfl
  | some Z => by
    simp only [GG, HH]
    split_ifs
    · exact le_rfl
    · exact max_le_max (by linarith [P.ok.e'_nonneg a i Z]) le_rfl

theorem GG_le_one (a : Option κ) (i : ℕ) (ω : Option κ) : GG s ν θ a i ω ≤ 1 :=
  (P.GG_le_HH a i ω).trans (P.HH_le_one a i ω)

theorem sum_e {a : Option κ} (ha : s.ehat a ≤ ν ^ 2) : ∑ K, s.m K * s.e a K ≤ ν ^ 2 := by
  have h1 := P.ok.e_le a 1 (mem_Icc.2 ⟨le_rfl, P.hN⟩)
  have h2 : 0 ≤ ∑ K, s.m K * s.e' a 1 K :=
    sum_nonneg fun K _ => mul_nonneg (P.ok.m_pos K).le (P.ok.e'_nonneg _ _ _)
  linarith

theorem sum_e' {a : Option κ} (ha : s.ehat a ≤ ν ^ 2) {i : ℕ} (hi : i ∈ Icc 1 s.N) :
    ∑ K, s.m K * s.e' a i K ≤ ν ^ 2 := by
  have h1 := P.ok.e_le a i hi
  have h2 : 0 ≤ ∑ K, s.m K * s.e a K :=
    sum_nonneg fun K _ => mul_nonneg (P.ok.m_pos K).le (P.ok.e_nonneg _ _)
  linarith

open Classical in
/-- The mass of the bad partners is small. -/
theorem sum_bad {a : Option κ} (ha : s.ehat a ≤ ν ^ 2) :
    ∑ K, s.m K * (if Bad s ν a K then 1 else 0) ≤ 2 * ν := by
  have hν := P.hν
  have h1 : ∀ K ∈ univ, s.m K * (if Bad s ν a K then (1 : ℝ) else 0) ≤
      s.m K * s.ehat (some K) / ν ^ 2 + s.m K * s.e a K / ν := by
    intro K _
    have hm := (P.ok.m_pos K).le
    have h2 := P.ok.ehat_nonneg (some K)
    have h3 := P.ok.e_nonneg a K
    rw [mul_div_assoc, mul_div_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hm
    split_ifs with hK
    · rcases hK with hK | hK
      · have : 1 ≤ s.ehat (some K) / ν ^ 2 := (one_le_div (by positivity)).2 hK.le
        have : 0 ≤ s.e a K / ν := by positivity
        linarith
      · have : 1 ≤ s.e a K / ν := (one_le_div (by positivity)).2 hK.le
        have : 0 ≤ s.ehat (some K) / ν ^ 2 := by positivity
        linarith
    · positivity
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← sum_div, ← sum_div]
  have h2 : (∑ K, s.m K * s.ehat (some K)) / ν ^ 2 ≤ ν ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ ν ^ 4 := P.ok.ehat_sum
      _ = _ := by ring
  have h3 : (∑ K, s.m K * s.e a K) / ν ≤ ν := by
    rw [div_le_iff₀ hν]
    calc _ ≤ ν ^ 2 := P.sum_e ha
      _ = _ := by ring
  have h4 : ν ^ 2 ≤ ν := by nlinarith [P.hν1]
  linarith

/-- The change from the numbers of the table to the states of the rows costs at most `ε`. This is one half of
(chg) in the proof of `p:rep`. -/
theorem compare {a a' : Option κ} (ha : s.ehat a ≤ ν ^ 2) (ha' : s.ehat a' ≤ ν ^ 2) {i j : ℕ}
    (hi : i ∈ Icc 1 s.N) (hj : j ∈ Icc 1 s.N) :
    ∑ Z, s.m Z * (s.Dle a Z i * s.H a' Z j) - ε ≤ ip (wt s b) (DD s b ν a (i - 1)) (GG s ν θ a' j) := by
  classical
  have b0 := P.b_pos
  have hC := P.hC
  have key : ∀ Z ∈ univ, s.m Z * (s.Dle a Z i * s.H a' Z j) ≤
      2 / b * s.m Z * (DD s b ν a (i - 1) (some Z) * GG s ν θ a' j (some Z)) +
      (s.m Z * (s.Dle a Z i - s.Dle a Z (i - 1)) + C₀ * (s.m Z * (if Bad s ν a Z then 1 else 0)) +
        C₀ * (s.m Z * (if Bad s ν a' Z then 1 else 0)) + C₀ * θ * s.m Z + C₀ * (s.m Z * s.e' a' j Z)) := by
    intro Z _
    have hm := (P.ok.m_pos Z).le
    have h1 := P.Dle_nonneg a Z (i - 1)
    have h2 := P.Dle_le a Z (i := i - 1) (by have := (mem_Icc.1 hi).2; omega)
    have h3 := P.Dle_mono a Z (Nat.sub_le i 1)
    have h4 := P.ok.H_nonneg a' Z j
    have h5 := P.ok.H_le_one a' Z j
    have h6 := P.ok.e'_nonneg a' j Z
    have h7 := P.θ_pos
    have e1 : s.Dle a Z i * s.H a' Z j ≤ (s.Dle a Z i - s.Dle a Z (i - 1)) + s.Dle a Z (i - 1) * s.H a' Z j := by
      nlinarith
    have e2 : s.Dle a Z (i - 1) * s.H a' Z j ≤ C₀ := by nlinarith
    have e3 : 0 ≤ C₀ * θ := by positivity
    have e4 : 0 ≤ C₀ * s.e' a' j Z := by positivity
    have goal : s.Dle a Z i * s.H a' Z j ≤
        2 / b * (DD s b ν a (i - 1) (some Z) * GG s ν θ a' j (some Z)) +
        ((s.Dle a Z i - s.Dle a Z (i - 1)) + C₀ * (if Bad s ν a Z then 1 else 0) +
          C₀ * (if Bad s ν a' Z then 1 else 0) + C₀ * θ + C₀ * s.e' a' j Z) := by
      simp only [DD, GG]
      by_cases hB : Bad s ν a Z
      · simp only [hB, ite_true]
        split_ifs <;> linarith
      · by_cases hB' : Bad s ν a' Z
        · simp only [hB, hB', ite_true, ite_false]
          linarith
        · simp only [hB, hB', ite_false]
          have e5 : 2 / b * (b / 2 * s.Dle a Z (i - 1) * max (s.H a' Z j - θ - s.e' a' j Z) 0) =
              s.Dle a Z (i - 1) * max (s.H a' Z j - θ - s.e' a' j Z) 0 := by
            field_simp
          rw [e5]
          have e6 := mul_le_mul_of_nonneg_left (le_max_left (s.H a' Z j - θ - s.e' a' j Z) 0) h1
          have e7 : s.Dle a Z (i - 1) * (θ + s.e' a' j Z) ≤ C₀ * (θ + s.e' a' j Z) :=
            mul_le_mul_of_nonneg_right h2 (by linarith)
          linarith
    calc _ ≤ _ := mul_le_mul_of_nonneg_left goal hm
      _ = _ := by ring
  have h1 := sum_le_sum key
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← mul_sum, P.ok.sum_m] at h1
  rw [ip_option]
  have h2 := P.ok.D_cell a i hi
  have h3 := mul_le_mul_of_nonneg_left (P.sum_bad ha) hC.le
  have h4 := mul_le_mul_of_nonneg_left (P.sum_bad ha') hC.le
  have h5 := mul_le_mul_of_nonneg_left (P.sum_e' ha' hj) hC.le
  have h6 := P.herr
  have h7 : DD s b ν a (i - 1) none = 0 := rfl
  rw [h7]
  linarith

theorem mean_DD_le (a : Option κ) (i : ℕ) : mean (wt s b) (DD s b ν a i) ≤ s.lam a i := by
  have b0 := P.b_pos
  simp only [mean, Fintype.sum_option, wt, Sys.lam]
  have h7 : DD s b ν a i none = 0 := rfl
  rw [h7, mul_zero, zero_add]
  refine sum_le_sum fun Z _ => ?_
  have hm := (P.ok.m_pos Z).le
  have h1 := P.Dle_nonneg a Z i
  simp only [DD]
  split_ifs
  · rw [mul_zero]; positivity
  · apply le_of_eq; field_simp

theorem le_mean_DD {a : Option κ} (ha : s.ehat a ≤ ν ^ 2) {i : ℕ} (hi : i ∈ Icc 1 s.N) :
    s.lam a i - ε ≤ mean (wt s b) (DD s b ν a (i - 1)) := by
  classical
  have b0 := P.b_pos
  have hC := P.hC
  have key : ∀ Z ∈ univ, s.m Z * s.Dle a Z i ≤ 2 / b * s.m Z * DD s b ν a (i - 1) (some Z) +
      (s.m Z * (s.Dle a Z i - s.Dle a Z (i - 1)) + C₀ * (s.m Z * (if Bad s ν a Z then 1 else 0))) := by
    intro Z _
    have hm := (P.ok.m_pos Z).le
    have h2 := P.Dle_le a Z (i := i - 1) (by have := (mem_Icc.1 hi).2; omega)
    simp only [DD]
    split_ifs
    · nlinarith
    · apply le_of_eq; field_simp; ring
  have h1 := sum_le_sum key
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at h1
  simp only [mean, Fintype.sum_option, wt, Sys.lam]
  have h2 := P.ok.D_cell a i hi
  have h3 := mul_le_mul_of_nonneg_left (P.sum_bad ha) hC.le
  have h6 := P.herr
  have h7 : DD s b ν a (i - 1) none = 0 := rfl
  have h8 := P.hν
  have h9 := P.θ_pos
  have h10 : 0 ≤ C₀ * (2 * ν + θ + ν ^ 2) := by positivity
  rw [h7]
  linarith

/-- (S4) gives the inequality of (R3) and (R4). -/
theorem GG_le_exp (a : Option κ) (L : κ) {j j' l : ℕ} (hj : j ∈ Icc 1 s.N) (hj' : j' ≤ j) (hl : l ≤ s.N)
    (hτ : s.τ (some L) l ≤ s.τ a j + 5 / s.R) :
    GG s ν θ a j (some L) ≤ Real.exp (-2 * ip (wt s b) (DD s b ν (some L) l) (DD s b ν a j')) := by
  have b0 := P.b_pos
  have h1 := P.ok.s4 a L j hj l hl hτ
  have h2 : GG s ν θ a j (some L) ≤ max (s.H a L j - s.e' a j L) 0 := by
    simp only [GG]
    split_ifs
    · exact le_max_right _ _
    · exact max_le_max (by linarith [P.θ_pos]) le_rfl
  refine h2.trans (max_le ?_ (Real.exp_pos _).le)
  refine (sub_le_iff_le_add.2 h1).trans (Real.exp_le_exp.2 ?_)
  have h3 : ip (wt s b) (DD s b ν (some L) l) (DD s b ν a j') ≤
      b / 2 * ∑ Z, s.m Z * (s.Dle a Z j * s.Dle (some L) Z l) := by
    rw [ip_option, mul_sum]
    have h7 : DD s b ν (some L) l none = 0 := rfl
    rw [h7, zero_mul, mul_zero, zero_add]
    refine sum_le_sum fun Z _ => ?_
    have hm := (P.ok.m_pos Z).le
    have hD : ∀ (a' : Option κ) (i i' : ℕ), i ≤ i' → DD s b ν a' i (some Z) ≤ b / 2 * s.Dle a' Z i' := by
      intro a' i i' hi
      simp only [DD]
      split_ifs
      · exact mul_nonneg (by linarith) (P.Dle_nonneg _ _ _)
      · exact mul_le_mul_of_nonneg_left (P.Dle_mono a' Z hi) (by linarith)
    calc _ ≤ 2 / b * s.m Z * ((b / 2 * s.Dle (some L) Z l) * (b / 2 * s.Dle a Z j)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (hD _ _ _ le_rfl) (hD _ _ _ hj') (P.DD_nonneg _ _ _)
            (mul_nonneg (by linarith) (P.Dle_nonneg _ _ _))
      _ = _ := by field_simp
  have h4 : 0 ≤ ∑ Z, s.m Z * (s.Dle a Z j * s.Dle (some L) Z l) :=
    sum_nonneg fun Z _ => mul_nonneg (P.ok.m_pos Z).le (mul_nonneg (P.Dle_nonneg _ _ _) (P.Dle_nonneg _ _ _))
  have h5 : b * ∑ Z, s.m Z * (s.Dle a Z j * s.Dle (some L) Z l) ≤
      β * ∑ Z, s.m Z * (s.Dle a Z j * s.Dle (some L) Z l) :=
    mul_le_mul_of_nonneg_right (by rw [P.hβ]; nlinarith [P.hq]) h4
  linarith

theorem U_nonneg (a : Option κ) (Z : κ) (i : ℕ) : 0 ≤ s.U a Z i :=
  sum_nonneg fun L _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (P.ok.m_pos L).le (P.ok.D_nonneg _ _ _ _)) (P.Dle_nonneg _ _ _)

theorem rho_pos (a : Option κ) (K : κ) (i j : ℕ) : 0 < s.rho hb η a K i j :=
  P.hη.trans_le ((le_max_right _ _).trans (le_max_right _ _))

/-- (R2) for the cells: the surplus of free claims pays for the errors. -/
theorem r2_cells {a : Option κ} {Z : κ} (hZ : ¬ Bad s ν a Z) {c : ℕ} (hc : c ≤ s.N) :
    HH s ν θ a c (some Z) +
      (1 + q / 2) * (b * ∑ i ∈ Icc 1 c, ∑ j ∈ Icc 1 s.N, s.rho hb η a Z i j * s.D a Z i j) +
      b * ∑ i ∈ Icc 1 c, HH s ν θ a i (some Z) * s.U a Z i ≤ 1 := by
  have b0 := P.b_pos
  have hq := P.hq
  have hν := P.hν
  have he : s.e a Z ≤ ν := by
    simp only [Bad, not_or, not_lt] at hZ
    exact hZ.2
  set r : ℕ → ℝ := fun c => b * ∑ i ∈ Icc 1 c, ∑ j ∈ Icc 1 s.N, s.rho hb η a Z i j * s.D a Z i j with hr
  set F' : ℕ → ℝ := fun c => b * ∑ i ∈ Icc 1 c, s.H a Z i * s.U a Z i with hF'
  set F : ℕ → ℝ := fun c => b * ∑ i ∈ Icc 1 c, HH s ν θ a i (some Z) * s.U a Z i with hF
  have r0 : ∀ c, 0 ≤ r c := fun c => mul_nonneg b0.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (P.rho_pos _ _ _ _).le (P.ok.D_nonneg _ _ _ _))
  have FF' : ∀ c, F c ≤ F' c := fun c => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (P.HH_le a i Z) (P.U_nonneg a Z i)) b0.le
  have F'0 : ∀ c, 0 ≤ F' c := fun c => mul_nonneg b0.le (sum_nonneg fun i _ =>
    mul_nonneg (P.ok.H_nonneg _ _ _) (P.U_nonneg a Z i))
  have s3 : ∀ c ∈ Icc 1 s.N, s.H a Z c + (1 + q) * (r c + F' c) ≤ 1 + ν := by
    intro c hc
    have := P.ok.s3 a Z c hc
    rw [P.hβ] at this
    simp only [hr, hF']
    linarith
  have hHH : ∀ c, HH s ν θ a c (some Z) = max (s.H a Z c - θ) 0 := fun c => by simp only [HH, hZ, ite_false]
  have hFle : ∀ c ≤ s.N, F c ≤ 1 + ν - θ := by
    intro c
    induction c with
    | zero => intro _; simp only [hF]; simp; linarith [P.hθ1]
    | succ c ih =>
      intro hc
      have hc1 : c + 1 ∈ Icc 1 s.N := mem_Icc.2 ⟨by omega, hc⟩
      by_cases h0 : s.H a Z (c + 1) ≤ θ
      · have : F (c + 1) = F c := by
          simp only [hF]
          rw [sum_Icc_succ_top (by omega), hHH (c + 1), max_eq_right (by linarith), zero_mul, add_zero]
        rw [this]; exact ih (by omega)
      · have h1 := s3 _ hc1
        have h2 := FF' (c + 1)
        have h3 := r0 (c + 1)
        have h4 := F'0 (c + 1)
        nlinarith
  change HH s ν θ a c (some Z) + (1 + q / 2) * r c + F c ≤ 1
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · have h1 : r 0 = 0 := by simp [hr]
    have h2 : F 0 = 0 := by simp [hF]
    rw [h1, h2]
    linarith [P.HH_le_one a 0 (some Z)]
  have h1 := s3 c (mem_Icc.2 ⟨hc0, hc⟩)
  have h2 := FF' c
  have h3 := r0 c
  have h4 := F'0 c
  have h5 : 2 * ν ≤ θ := by
    rw [P.hθ]
    have : 0 ≤ 2 / q * ν := by positivity
    linarith
  rw [hHH]
  by_cases h0 : θ < s.H a Z c
  · rw [max_eq_left (by linarith)]
    nlinarith
  · push Not at h0
    rw [max_eq_right (by linarith), zero_add]
    by_cases h6 : 2 * ν ≤ q * r c
    · have := P.ok.H_nonneg a Z c
      nlinarith
    · push Not at h6
      have h7 := hFle c hc
      have h8 : (1 + q / 2) * r c ≤ (1 + 2 / q) * ν := by
        have : r c ≤ 2 * ν / q := by rw [le_div_iff₀ hq]; linarith
        calc _ ≤ (1 + q / 2) * (2 * ν / q) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by field_simp; ring
      have h9 : θ = ν + (1 + 2 / q) * ν := by rw [P.hθ]; ring
      linarith

end Hyp

end TriangleGame.Rep
