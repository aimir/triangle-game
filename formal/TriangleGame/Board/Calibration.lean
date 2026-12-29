module

public import TriangleGame.Board.Turn
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# The calibration theorem (Theorem 9 of the text)

For every class `k` of turns there is a potential `pot = ∑ lam`. Its derivative in the direction of a free claim
at the pair `e` is `grad e`. The rule claims the pairs with the smallest `grad`. The invariant of the proof is
`pot ≤ 1 + q * grad e` for all open pairs `e` (`pot_le`).
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {E : Type*}

namespace Calibration

/-! ### The choice of the pairs with the smallest value -/

theorem exists_smallest [DecidableEq E] (G : E → ℝ) (O : Finset E) (f : ℕ) :
    ∃ S ⊆ O, (f ≤ O.card → S.card = f) ∧ ∀ a ∈ S, ∀ b ∈ O, b ∉ S → G a ≤ G b := by
  induction f with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ f ih =>
    by_cases h : f + 1 ≤ O.card
    · obtain ⟨S, hS, hc, hm⟩ := ih
      have hc := hc (by omega)
      have hne : (O \ S).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hS]; omega
      obtain ⟨a, ha, hmin⟩ := exists_min_image (O \ S) G hne
      rw [mem_sdiff] at ha
      refine ⟨insert a S, insert_subset ha.1 hS, fun _ => by rw [card_insert_of_notMem ha.2, hc], ?_⟩
      intro x hx b hb hbS
      rw [mem_insert, not_or] at hbS
      rcases mem_insert.1 hx with rfl | hx
      · exact hmin b (mem_sdiff.2 ⟨hb, hbS.2⟩)
      · exact hm x hx b hb hbS.2
    · exact ⟨O, Subset.rfl, fun h' => absurd h' h, fun _ _ b hb hb' => absurd hb hb'⟩

/-- `f` elements of `O` with the smallest values of `G`. -/
noncomputable def pick [DecidableEq E] (G : E → ℝ) (O : Finset E) (f : ℕ) : Finset E :=
  (exists_smallest G O f).choose

theorem pick_sub [DecidableEq E] (G : E → ℝ) (O : Finset E) (f : ℕ) : pick G O f ⊆ O :=
  (exists_smallest G O f).choose_spec.1

theorem pick_card [DecidableEq E] (G : E → ℝ) (O : Finset E) (f : ℕ) (h : f ≤ O.card) :
    (pick G O f).card = f :=
  (exists_smallest G O f).choose_spec.2.1 h

theorem pick_min [DecidableEq E] (G : E → ℝ) (O : Finset E) (f : ℕ) :
    ∀ a ∈ pick G O f, ∀ b ∈ O, b ∉ pick G O f → G a ≤ G b :=
  (exists_smallest G O f).choose_spec.2.2

/-! ### The quantities of the proof -/

/-- `Δ_F`, the change of `X_F` in turn `s`. -/
noncomputable def dlt (P : Course E) (F : Test E) (s : ℕ) : ℝ :=
  ∑ e ∈ (P s).free, F P s e - (P s).free.card * F P s (P s).m

/-- The change of `A_F` in turn `s`. -/
noncomputable def asz (P : Course E) (F : Test E) (s : ℕ) : ℝ :=
  ∑ e ∈ (P s).free, |F P s e| + (P s).free.card * |F P s (P s).m|

/-- `X_F^k`: only the turns of class `k`; the class of a turn is `cls f` for its number `f` of free claims. -/
noncomputable def Xk (cls : ℕ → ℕ) (k : ℕ) (P : Course E) (F : Test E) (t : ℕ) : ℝ :=
  ∑ s ∈ range t, if cls (P s).free.card = k then dlt P F s else 0

/-- `A_F^k`. -/
noncomputable def Ak (cls : ℕ → ℕ) (k : ℕ) (P : Course E) (F : Test E) (t : ℕ) : ℝ :=
  ∑ s ∈ range t, if cls (P s).free.card = k then asz P F s else 0

variable [DecidableEq E]

/-- `λ_F`. -/
noncomputable def lam (cls : ℕ → ℕ) (k : ℕ) (c q : ℝ) (B : Finset E) (w : ℝ) (P : Course E) (F : Test E)
    (t : ℕ) : ℝ :=
  w * Real.exp (c / q * Xk cls k P F t - 23 * c * (c / q) * Ak cls k P F t - 2 * c * Vsum B P F t)

/-- `G`. -/
noncomputable def grad {ι : Type*} [Fintype ι] (cls : ℕ → ℕ) (k : ℕ) (c q : ℝ) (B : Finset E) (w : ι → ℝ)
    (F : ι → Test E) (P : Course E) (t : ℕ) (e : E) : ℝ :=
  ∑ i, c / q * lam cls k c q B (w i) P (F i) t * F i P t e

omit [DecidableEq E] in
theorem abs_dlt_le (P : Course E) (F : Test E) (s : ℕ) : |dlt P F s| ≤ asz P F s := by
  unfold dlt asz
  refine (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) ?_)
  rw [abs_mul, Nat.abs_cast]

omit [DecidableEq E] in
theorem asz_nonneg (P : Course E) (F : Test E) (s : ℕ) : 0 ≤ asz P F s :=
  (abs_nonneg _).trans (abs_dlt_le P F s)

omit [DecidableEq E] in
theorem asz_le (P : Course E) (F : Test E) (s : ℕ) (hF : ∀ e, |F P s e| ≤ 1) :
    asz P F s ≤ 2 * (P s).free.card := by
  unfold asz
  have h1 : ∑ e ∈ (P s).free, |F P s e| ≤ (P s).free.card := by
    simpa using sum_le_card_nsmul (P s).free _ 1 fun e _ => hF e
  have h2 : ((P s).free.card : ℝ) * |F P s (P s).m| ≤ (P s).free.card * 1 :=
    mul_le_mul_of_nonneg_left (hF _) (Nat.cast_nonneg _)
  linarith

theorem le_mov (B : Finset E) (P : Course E) (F : Test E) (s : ℕ) {e : E} (he : e ∈ opn B P (s + 1)) :
    |F P (s + 1) e - F P s e| ≤ mov B P F s := by
  unfold mov
  rw [dite_eq_left ⟨e, he⟩]
  exact le_sup' (fun e => |F P (s + 1) e - F P s e|) he

theorem mov_nonneg (B : Finset E) (P : Course E) (F : Test E) (s : ℕ) : 0 ≤ mov B P F s := by
  by_cases h : (opn B P (s + 1)).Nonempty
  · obtain ⟨e, he⟩ := h
    exact (abs_nonneg _).trans (le_mov B P F s he)
  · unfold mov
    rw [dite_eq_right h]

theorem mov_le (B : Finset E) (P : Course E) (F : Test E) (s : ℕ) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ e ∈ opn B P (s + 1), |F P (s + 1) e - F P s e| ≤ v) : mov B P F s ≤ v := by
  unfold mov
  split_ifs with h'
  · exact sup'_le _ _ h
  · exact hv

theorem opn_anti (B : Finset E) (P : Course E) {s t : ℕ} (h : s ≤ t) : opn B P t ⊆ opn B P s := by
  unfold opn closedAt
  exact sdiff_subset_sdiff Subset.rfl (biUnion_subset_biUnion_of_subset_left _ (range_subset_range.2 h))

theorem opn_congr (B : Finset E) {P P' : Course E} {t : ℕ} (h : ∀ s < t, P s = P' s) :
    opn B P t = opn B P' t := by
  unfold opn closedAt
  congr 1
  exact biUnion_congr rfl fun s hs => by rw [h s (mem_range.1 hs)]

/-- The rule can be computed from the turns before `t`. -/
theorem lam_congr (cls : ℕ → ℕ) (k : ℕ) (c q : ℝ) (B : Finset E) (w : ℝ) {F : Test E} (hA : Adapted F)
    {P P' : Course E} {t : ℕ} (h : ∀ s < t, P s = P' s) :
    lam cls k c q B w P F t = lam cls k c q B w P' F t := by
  have hs : ∀ s < t, P s = P' s ∧ F P s = F P' s := fun s hs => ⟨h s hs, hA _ _ _ fun r hr => h r (hr.trans hs)⟩
  have h1 : Xk cls k P F t = Xk cls k P' F t := sum_congr rfl fun s hs' => by
    obtain ⟨a, b⟩ := hs s (mem_range.1 hs')
    unfold dlt
    rw [a, b]
  have h2 : Ak cls k P F t = Ak cls k P' F t := sum_congr rfl fun s hs' => by
    obtain ⟨a, b⟩ := hs s (mem_range.1 hs')
    unfold asz
    rw [a, b]
  have h3 : Vsum B P F t = Vsum B P' F t := sum_congr rfl fun s hs' => by
    have hst := mem_range.1 hs'
    have a : F P (s + 1) = F P' (s + 1) := hA _ _ _ fun r hr => h r (by omega)
    have b : opn B P (s + 1) = opn B P' (s + 1) := opn_congr B fun r hr => h r (by omega)
    unfold mov
    simp only [a, b, (hs s hst).2]
  unfold lam
  rw [h1, h2, h3]

theorem grad_congr {ι : Type*} [Fintype ι] (cls : ℕ → ℕ) (k : ℕ) (c q : ℝ) (B : Finset E) (w : ι → ℝ)
    {F : ι → Test E} (hA : ∀ i, Adapted (F i)) {P P' : Course E} {t : ℕ} (h : ∀ s < t, P s = P' s) :
    grad cls k c q B w F P t = grad cls k c q B w F P' t := by
  funext e
  exact sum_congr rfl fun i _ => by rw [lam_congr cls k c q B (w i) (hA i) h, hA i _ _ _ h]

/-! ### One turn -/

/-- The estimate for one test in one turn. `l`, `l'` are the values of `λ_F` before and after the turn, `x` and
`x'` the values of the test at a pair that stays open; `d`, `a`, `r` are the changes of `X_F`, `A_F`, `V_F`. -/
theorem step_one {c q l l' d a r x x' : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 40) (hq : 0 < q) (hl : 0 ≤ l)
    (hd : |d| ≤ a) (ha : a ≤ 2 * q) (hr : r ≤ 2) (hx : |x| ≤ 1) (hxx : |x' - x| ≤ r)
    (hl' : l' = l * Real.exp (c / q * d - 23 * c * (c / q) * a - 2 * c * r)) :
    l' - l ≤ c / q * l * d + c * (l' * x' - l * x) := by
  obtain ⟨y, hy⟩ : ∃ y, y = c / q * a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = c / q * d := ⟨_, rfl⟩
  have hk : 0 < c / q := by positivity
  have ha0 : 0 ≤ a := (abs_nonneg _).trans hd
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hxx
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy2 : y ≤ 2 * c := by
    have := mul_le_mul_of_nonneg_left ha hk.le
    have e : c / q * (2 * q) = 2 * c := by field_simp
    rw [hy]; linarith
  have hzy : |z| ≤ y := by
    rw [hz, hy, abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left hd hk.le
  obtain ⟨u, hu⟩ : ∃ u, u = z - 23 * c * y - 2 * c * r := ⟨_, rfl⟩
  have hlu : l' = l * Real.exp u := by
    rw [hl', hu, hz, hy]; congr 2; ring
  have hzy' := abs_le.1 hzy
  have hcy : 0 ≤ c * y := by positivity
  have hcr : 0 ≤ c * r := by positivity
  have hcy' : 23 * (c * y) ≤ y := by nlinarith
  have hu1 : |u| ≤ 2 * y + 2 * (c * r) := by
    rw [abs_le]; constructor <;> nlinarith
  have hcr2 : c * r ≤ 2 * c := by nlinarith
  have hu2 : |u| ≤ 1 / 5 := by linarith
  have husq : u ^ 2 ≤ 16 * (c * y) + 16 * (c * (c * r)) := by
    have h1 : u ^ 2 ≤ (2 * y + 2 * (c * r)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu1 2
    have h2 : y * y ≤ 2 * c * y := mul_le_mul_of_nonneg_right hy2 hy0
    have h3 : (c * r) * (c * r) ≤ 2 * c * (c * r) := mul_le_mul_of_nonneg_right hcr2 hcr
    nlinarith [sq_nonneg (y - c * r)]
  have hexp := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hu2.trans (by norm_num)))
  have husq' : u ^ 2 ≤ 1 / 5 * |u| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hu2 (abs_nonneg _)
  have hE1 : |Real.exp u - 1| ≤ 6 / 5 * |u| := by
    have := neg_abs_le u
    have := le_abs_self u
    rw [abs_le]; constructor <;> linarith
  have hE2 : Real.exp u ≤ 13 / 10 := by linarith [(abs_le.1 hE1).2]
  have hE0 := (Real.exp_pos u).le
  -- the change of the gradient
  have hG : |Real.exp u * x' - x| ≤ 6 / 5 * |u| + 13 / 10 * r := by
    have e : Real.exp u * x' - x = Real.exp u * (x' - x) + (Real.exp u - 1) * x := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hE0]
    have h1 : Real.exp u * |x' - x| ≤ 13 / 10 * r := mul_le_mul hE2 hxx (abs_nonneg _) (by norm_num)
    have h2 : |Real.exp u - 1| * |x| ≤ 6 / 5 * |u| * 1 := mul_le_mul hE1 hx (abs_nonneg _) (by positivity)
    linarith
  have hG' : -(c * (6 / 5 * |u| + 13 / 10 * r)) ≤ c * (Real.exp u * x' - x) := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hG).1 hc.le
    linarith
  have hcu : c * |u| ≤ 2 * (c * y) + 2 * (c * (c * r)) := by
    have := mul_le_mul_of_nonneg_left hu1 hc.le
    linarith
  have hccr : c * (c * r) ≤ 1 / 40 * (c * r) := mul_le_mul_of_nonneg_right hc' hcr
  have key : Real.exp u - 1 ≤ z + c * (Real.exp u * x' - x) := by
    have h1 : Real.exp u ≤ 1 + u + u ^ 2 := by linarith [hexp.2]
    nlinarith
  have := mul_le_mul_of_nonneg_left key hl
  calc l' - l = l * (Real.exp u - 1) := by rw [hlu]; ring
    _ ≤ l * (z + c * (Real.exp u * x' - x)) := this
    _ = c / q * l * d + c * (l' * x' - l * x) := by rw [hlu, hz]; ring

/-! ### The potential stays bounded -/

section bound

variable {ι : Type*} [Fintype ι] (cls : ℕ → ℕ) (k : ℕ) {c : ℝ} {q : ℕ} (B : Finset E) (w : ι → ℝ)
  (F : ι → Test E) (P : Course E)

theorem lam_succ (c q : ℝ) (w : ℝ) (F : Test E) (t : ℕ) :
    lam cls k c q B w P F (t + 1) = lam cls k c q B w P F t *
      Real.exp (c / q * (if cls (P t).free.card = k then dlt P F t else 0)
        - 23 * c * (c / q) * (if cls (P t).free.card = k then asz P F t else 0) - 2 * c * mov B P F t) := by
  unfold lam Xk Ak Vsum
  rw [sum_range_succ, sum_range_succ, sum_range_succ, mul_assoc w, ← Real.exp_add]
  congr 2
  ring

/-- The invariant: `Φ ≤ 1 + q G(e)` for all open pairs `e`. -/
theorem pot_le (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i ≤ 1)
    (hsym : ∀ e, ∑ i, w i * F i P 0 e = 0)
    (hF : ∀ i t e, |F i P t e| ≤ 1) (hc : 0 < c) (hc' : c ≤ 1 / 40) (hq : 0 < q) {T : ℕ}
    (hL : Legal B P T) (hf : ∀ t < T, (P t).free.card ≤ q)
    (hrule : ∀ t < T, cls (P t).free.card = k → ∀ e ∈ (P t).free, ∀ e' ∈ opn B P (t + 1),
      grad cls k c q B w F P t e ≤ grad cls k c q B w F P t e') :
    ∀ t ≤ T, ∀ e ∈ opn B P t,
      ∑ i, lam cls k c q B (w i) P (F i) t ≤ 1 + q * grad cls k c q B w F P t e := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  intro t
  induction t with
  | zero =>
    intro _ e _
    have h0 : ∀ i, lam cls k c q B (w i) P (F i) 0 = w i := fun i => by simp [lam, Xk, Ak, Vsum]
    have h1 : grad cls k c q B w F P 0 e = 0 := by
      unfold grad
      simp only [h0]
      rw [← mul_zero (c / q), ← hsym e, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp only [h0, h1, mul_zero, add_zero]
    exact hw1
  | succ t ih =>
    intro ht e he
    have htT : t < T := ht
    have ih := ih htT.le
    have hfq : ((P t).free.card : ℝ) ≤ q := by exact_mod_cast hf t htT
    -- the sum of the estimates for one test
    have hstep : ∑ i, lam cls k c q B (w i) P (F i) (t + 1) - ∑ i, lam cls k c q B (w i) P (F i) t
        ≤ ∑ i, c / q * lam cls k c q B (w i) P (F i) t *
            (if cls (P t).free.card = k then dlt P (F i) t else 0)
          + (q * grad cls k c q B w F P (t + 1) e - q * grad cls k c q B w F P t e) := by
      unfold grad
      rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := step_one (x := F i P t e) (x' := F i P (t + 1) e) (q := (q : ℝ)) hc hc' hq'
        (l := lam cls k c q B (w i) P (F i) t) (mul_nonneg (hw i).le (Real.exp_pos _).le)
        (d := if cls (P t).free.card = k then dlt P (F i) t else 0)
        (a := if cls (P t).free.card = k then asz P (F i) t else 0) (r := mov B P (F i) t)
        (by split_ifs
            · exact abs_dlt_le _ _ _
            · simp)
        (by split_ifs
            · exact (asz_le P (F i) t (hF i t)).trans (by linarith)
            · positivity)
        (mov_le _ _ _ _ (by norm_num) fun e _ => by
          have h1 := abs_le.1 (hF i (t + 1) e)
          have h2 := abs_le.1 (hF i t e)
          rw [abs_le]; constructor <;> linarith)
        (hF i t e) (le_mov B P (F i) t he) (lam_succ cls k B P c q (w i) (F i) t)
      refine this.trans (le_of_eq ?_)
      field_simp
    have heo : e ∈ opn B P t := opn_anti B P (Nat.le_succ t) he
    have h1 := ih e heo
    suffices h : ∑ i, lam cls k c q B (w i) P (F i) t + ∑ i, c / q * lam cls k c q B (w i) P (F i) t *
        (if cls (P t).free.card = k then dlt P (F i) t else 0) ≤ 1 + q * grad cls k c q B w F P t e by
      linarith
    by_cases hk : cls (P t).free.card = k
    · -- a turn of the class `k`
      have h2 := ih _ (hL.maker_mem t htT)
      have e1 : ∑ i, c / q * lam cls k c q B (w i) P (F i) t * dlt P (F i) t
          = ∑ e' ∈ (P t).free, (grad cls k c q B w F P t e' - grad cls k c q B w F P t (P t).m) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
        unfold grad dlt
        rw [sum_comm, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]; ring
      have e2 : ∑ e' ∈ (P t).free, (grad cls k c q B w F P t e' - grad cls k c q B w F P t (P t).m)
          ≤ (P t).free.card * (grad cls k c q B w F P t e - grad cls k c q B w F P t (P t).m) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun e' he' => by linarith [hrule t htT hk e' he' e he]
      simp only [ite_eq_left hk]
      rw [e1]
      rcases le_total (grad cls k c q B w F P t (P t).m) (grad cls k c q B w F P t e) with h | h
      · have := mul_le_mul_of_nonneg_right hfq (sub_nonneg.2 h)
        linarith
      · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (P t).free.card) (sub_nonneg.2 h)
        linarith
    · -- a turn of another class
      simp only [ite_eq_right hk, mul_zero, sum_const_zero, add_zero]
      exact h1

/-- The bound for one class and one sign. -/
theorem class_bound (hw : ∀ i, 0 < w i) (hF : ∀ i t e, |F i P t e| ≤ 1) (hc : 0 < c) (hc' : c ≤ 1 / 40)
    (hq : 0 < q) {t : ℕ} {e : E}
    (h : ∑ i, lam cls k c q B (w i) P (F i) t ≤ 1 + q * grad cls k c q B w F P t e) (i : ι) :
    Xk cls k P (F i) t ≤ q / c * Real.log (2 / w i) + 23 * c * Ak cls k P (F i) t + 2 * q * Vsum B P (F i) t := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : ∀ i, 0 < lam cls k c q B (w i) P (F i) t := fun i => mul_pos (hw i) (Real.exp_pos _)
  have h1 : q * grad cls k c q B w F P t e ≤ c * ∑ i, lam cls k c q B (w i) P (F i) t := by
    unfold grad
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h2 : c * lam cls k c q B (w i) P (F i) t * F i P t e ≤ c * lam cls k c q B (w i) P (F i) t * 1 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hF i t e)) (mul_pos hc (hl i)).le
    calc _ = c * lam cls k c q B (w i) P (F i) t * F i P t e := by field_simp
      _ ≤ _ := by linarith
  have hpos : 0 ≤ ∑ i, lam cls k c q B (w i) P (F i) t := sum_nonneg fun i _ => (hl i).le
  have h2 : ∑ i, lam cls k c q B (w i) P (F i) t ≤ 2 := by nlinarith
  have h3 : lam cls k c q B (w i) P (F i) t ≤ 2 :=
    (single_le_sum (fun i _ => (hl i).le) (mem_univ i)).trans h2
  have h4 : c / q * Xk cls k P (F i) t - 23 * c * (c / q) * Ak cls k P (F i) t - 2 * c * Vsum B P (F i) t
      ≤ Real.log (2 / w i) := by
    rw [Real.le_log_iff_exp_le (div_pos two_pos (hw i)), le_div_iff₀ (hw i), mul_comm]
    exact h3
  have h5 := mul_le_mul_of_nonneg_left h4 (div_pos hq' hc).le
  have h6 : q / c * (c / q * Xk cls k P (F i) t - 23 * c * (c / q) * Ak cls k P (F i) t
      - 2 * c * Vsum B P (F i) t)
      = Xk cls k P (F i) t - 23 * c * Ak cls k P (F i) t - 2 * q * Vsum B P (F i) t := by
    field_simp
  linarith

end bound

/-! ### The classes -/

/-- The class of a turn with `f` free claims: the number `k` with `(k-1) C₀/j < n/(q f) ≤ k C₀/j`. -/
noncomputable def cl (j n q : ℕ) (C₀ : ℝ) (f : ℕ) : ℕ := ⌈(n : ℝ) / (q * f) * j / C₀⌉₊

theorem sum_classes {j t : ℕ} (κ : ℕ → ℕ) (h : ∀ s < t, κ s ∈ Icc 1 j) (a : ℕ → ℝ) :
    ∑ k ∈ Icc 1 j, ∑ s ∈ range t, (if κ s = k then a s else 0) = ∑ s ∈ range t, a s := by
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_ite_eq, ite_eq_left (h s (mem_range.1 hs))]

end Calibration

open Calibration

variable [DecidableEq E]

/-- Theorem 9 (`B:cal`). There is a rule that chooses `f` free claims from the set `O` of the pairs that are
available, such that all tests of the family are calibrated as long as an open pair is left. -/
theorem calibration {ι : Type*} [Fintype ι] (B : Finset E) (F : ι → Test E) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i ≤ 1) (neg : ι → ι) (hneg : ∀ i, F (neg i) = fun P t e => -F i P t e)
    (hwneg : ∀ i, w (neg i) = w i) (hinv : ∀ i, neg (neg i) = i)
    (hF : ∀ i P t e, |F i P t e| ≤ 1) (hA : ∀ i, Adapted (F i))
    (j n q : ℕ) (hj : 40 ≤ j) (hn : 0 < n) (hq : 0 < q) (C₀ : ℝ) (hC : 0 < C₀) :
    ∃ rule : Course E → ℕ → Finset E → ℕ → Finset E,
      (∀ O f, Adapted fun P t => rule P t O f) ∧
      (∀ P t O f, rule P t O f ⊆ O) ∧
      (∀ P t O f, f ≤ O.card → (rule P t O f).card = f) ∧
      ∀ P T, Legal B P T → (opn B P T).Nonempty →
        (∀ t < T, 0 < (P t).free.card ∧ (P t).free.card ≤ q ∧ gw n q P t ≤ C₀) →
        (∀ t < T, ∃ O, opn B P (t + 1) ⊆ O ∧ O ⊆ (opn B P t).erase (P t).m ∧
          (P t).free = rule P t O (P t).free.card) →
        ∀ i, ∀ t ≤ T, Calib j n q C₀ (w i) B P (F i) t := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) < 1 / j := by positivity
  have hc' : (1 : ℝ) / j ≤ 1 / 40 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hj)
  refine ⟨fun P t O f => pick (grad (cl j n q C₀) (cl j n q C₀ f) (1 / j) q B w F P t) O f, ?_,
    fun P t O f => pick_sub _ _ _, fun P t O f => pick_card _ _ _, ?_⟩
  · intro O f P P' t h
    simp only
    rw [grad_congr _ _ _ _ _ _ hA h]
  intro P T hL hopen hf hfree i t ht
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ, κ = fun s => cl j n q C₀ (P s).free.card := ⟨_, rfl⟩
  -- the value of `g` in a class
  have hg : ∀ s < t, κ s ∈ Icc 1 j ∧ |gw n q P s - κ s * (C₀ / j)| ≤ C₀ / j := by
    intro s hs
    obtain ⟨h0, -, h2⟩ := hf s (hs.trans_le ht)
    have hf0 : (0 : ℝ) < (P s).free.card := by exact_mod_cast h0
    have hgpos : 0 < gw n q P s := by unfold gw; positivity
    have hx : 0 < gw n q P s * j / C₀ := by positivity
    have hκs : κ s = ⌈gw n q P s * j / C₀⌉₊ := by rw [hκ]; rfl
    have hle := Nat.le_ceil (gw n q P s * j / C₀)
    have hlt := Nat.ceil_lt_add_one hx.le
    rw [← hκs] at hle hlt
    have hgx : gw n q P s = gw n q P s * j / C₀ * (C₀ / j) := by field_simp
    have hCj : 0 < C₀ / j := by positivity
    refine ⟨mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hκs]; exact Nat.ceil_pos.2 hx
    · rw [hκs, Nat.ceil_le, div_le_iff₀ hC, mul_comm (j : ℝ)]
      exact mul_le_mul_of_nonneg_right h2 hj0.le
    · have a := mul_le_mul_of_nonneg_right hle hCj.le
      have b := mul_le_mul_of_nonneg_right hlt.le hCj.le
      rw [← hgx] at a
      rw [add_mul, ← hgx] at b
      rw [abs_le]; constructor <;> linarith
  -- both signs of the bound for one class
  have hone : ∀ k, |Xk (cl j n q C₀) k P (F i) t| ≤ j * q * Real.log (2 / w i)
      + 23 / j * Ak (cl j n q C₀) k P (F i) t + 2 * q * Vsum B P (F i) t := by
    intro k
    obtain ⟨e, he⟩ := hopen
    have hsym : ∀ e, ∑ i, w i * F i P 0 e = 0 := by
      intro e
      have h1 : ∑ i, w (neg i) * F (neg i) P 0 e = ∑ i, w i * F i P 0 e :=
        Equiv.sum_comp (Function.Involutive.toPerm neg hinv) fun i => w i * F i P 0 e
      have h2 : ∑ i, w (neg i) * F (neg i) P 0 e = -∑ i, w i * F i P 0 e := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i _ => by rw [hneg, hwneg]; ring
      linarith
    have hpot := pot_le (cl j n q C₀) k B w F P hw hw1 hsym (fun i t e => hF i P t e) hc hc' hq hL
      (fun t ht => (hf t ht).2.1) (by
        intro t ht hk e he e' he'
        obtain ⟨O, hO1, -, hO3⟩ := hfree t ht
        have hn : e' ∉ (P t).free := by
          intro h
          have h1 := hL.free_sub t ht h
          have h2 := (mem_sdiff.1 he').2
          exact h2 (mem_biUnion.2 ⟨t, by simp, mem_insert_of_mem h1⟩)
        rw [hO3] at he hn
        have := pick_min _ _ _ e he e' (hO1 he') hn
        rwa [hk] at this) t ht e (opn_anti B P ht he)
    have hb := fun i => class_bound (cl j n q C₀) k B w F P hw (fun i t e => hF i P t e) hc hc' hq hpot i
    have e1 : (q : ℝ) / (1 / j) = j * q := by field_simp
    have e2 : 23 * (1 / (j : ℝ)) = 23 / j := by ring
    simp only [e1, e2] at hb
    have b1 := hb i
    have b2 := hb (neg i)
    have x1 : Xk (cl j n q C₀) k P (F (neg i)) t = -Xk (cl j n q C₀) k P (F i) t := by
      unfold Xk dlt
      rw [hneg, ← sum_neg_distrib]
      refine sum_congr rfl fun s _ => ?_
      split_ifs
      · rw [sum_neg_distrib]; ring
      · simp
    have x2 : Ak (cl j n q C₀) k P (F (neg i)) t = Ak (cl j n q C₀) k P (F i) t := by
      unfold Ak asz
      rw [hneg]
      simp only [abs_neg]
    have x3 : Vsum B P (F (neg i)) t = Vsum B P (F i) t := by
      have : ∀ a b : ℝ, |-a - -b| = |a - b| := fun a b => by rw [← abs_neg]; congr 1; ring
      unfold Vsum mov
      rw [hneg]
      simp only [this]
    rw [x1, x2, x3, hwneg] at b2
    rw [abs_le]; constructor <;> linarith
  -- the sum over the classes
  have hκI := fun s hs => (hg s hs).1
  have sA : ∑ k ∈ Icc 1 j, Ak (cl j n q C₀) k P (F i) t = Asum P (F i) t := by
    have := sum_classes κ hκI (asz P (F i))
    rw [hκ] at this
    exact this
  have hsum : ∑ k ∈ Icc 1 j, |Xk (cl j n q C₀) k P (F i) t| ≤ (j : ℝ) ^ 2 * q * Real.log (2 / w i)
      + 23 / j * Asum P (F i) t + 2 * j * q * Vsum B P (F i) t := by
    refine (sum_le_sum fun k _ => hone k).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, sA, Nat.card_Icc]
    simp only [nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  have hA0 : 0 ≤ Asum P (F i) t := sum_nonneg fun s _ => asz_nonneg P (F i) s
  constructor
  · have sX := sum_classes κ hκI (dlt P (F i))
    change |∑ s ∈ range t, dlt P (F i) s| ≤ _
    rw [← sX]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hκ]
    refine hsum.trans ?_
    unfold errF
    have : 23 / (j : ℝ) * Asum P (F i) t ≤ 24 / j * Asum P (F i) t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hj0.le) hA0
    linarith
  · have e1 : ∀ s ∈ range t, gw n q P s * ∑ e ∈ (P s).free, F i P s e - (n : ℝ) / q * F i P s (P s).m
        = κ s * (C₀ / j) * dlt P (F i) s + (gw n q P s - κ s * (C₀ / j)) * dlt P (F i) s := by
      intro s hs
      have h0 := (hf s ((mem_range.1 hs).trans_le ht)).1
      have hf0 : (0 : ℝ) < (P s).free.card := by exact_mod_cast h0
      have : gw n q P s * (P s).free.card = n / q := by unfold gw; field_simp
      rw [← this]; unfold dlt; ring
    rw [sum_congr rfl e1, sum_add_distrib]
    have b1 : |∑ s ∈ range t, κ s * (C₀ / j) * dlt P (F i) s|
        ≤ C₀ * ∑ k ∈ Icc 1 j, |Xk (cl j n q C₀) k P (F i) t| := by
      rw [← sum_classes κ hκI, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      have e2 : ∑ s ∈ range t, (if κ s = k then κ s * (C₀ / j) * dlt P (F i) s else 0)
          = k * (C₀ / j) * Xk (cl j n q C₀) k P (F i) t := by
        unfold Xk
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [hκ]
        simp only
        split_ifs with h
        · rw [h]
        · simp
      have hkj : (k : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hk).2
      have hkC : (k : ℝ) * (C₀ / j) ≤ C₀ := by
        have := mul_le_mul_of_nonneg_right hkj (div_pos hC hj0).le
        have e : (j : ℝ) * (C₀ / j) = C₀ := by field_simp
        linarith
      rw [e2, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hkC (abs_nonneg _)
    have b2 : |∑ s ∈ range t, (gw n q P s - κ s * (C₀ / j)) * dlt P (F i) s| ≤ C₀ / j * Asum P (F i) t := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      unfold Asum
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      rw [abs_mul]
      exact mul_le_mul (hg s (mem_range.1 hs)).2 (abs_dlt_le P (F i) s) (abs_nonneg _) (by positivity)
    have b3 := mul_le_mul_of_nonneg_left hsum hC.le
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ C₀ * ((j : ℝ) ^ 2 * q * Real.log (2 / w i) + 23 / j * Asum P (F i) t
          + 2 * j * q * Vsum B P (F i) t) + C₀ / j * Asum P (F i) t := by linarith
      _ = _ := by unfold errF; ring

end TriangleGame
