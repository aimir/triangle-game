module

public import TriangleGame.Board.Flags
public import TriangleGame.Board.Err

/-!
# Common part of the proof of Lemma 6 (`l:last`): tests of one row, and what depends only on the past
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-! ### Membership, monotonicity -/

theorem last_mem_Nb {A : Finset (Pr n)} {x y : Fin n} : y ∈ Nb A x ↔ s(x, y) ∈ A := by simp [Nb]

theorem last_mem_Ot {P : Course (Pr n)} {t : ℕ} {x y : Fin n} : y ∈ Ot P t x ↔ s(x, y) ∈ op P t := last_mem_Nb

theorem last_mem_Nt {P : Course (Pr n)} {t : ℕ} {x y : Fin n} : y ∈ Nt P t x ↔ ∃ s < t, (P s).m = s(x, y) := by
  simp [Nt, Nb, redAt]

theorem last_op_anti (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) : op P t ⊆ op P s := Calibration.opn_anti _ P h

theorem last_Ot_anti (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) (x : Fin n) : Ot P t x ⊆ Ot P s x := fun _ hy =>
  last_mem_Ot.2 (last_op_anti P h (last_mem_Ot.1 hy))

theorem last_Nt_mono (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) (x : Fin n) : Nt P s x ⊆ Nt P t x := fun _ hy => by
  obtain ⟨u, hu, e⟩ := last_mem_Nt.1 hy
  exact last_mem_Nt.2 ⟨u, hu.trans_le h, e⟩

theorem last_gs_nonneg (K : Cst) (P : Course (Pr n)) (s : ℕ) : 0 ≤ gs K P s := by
  unfold gs gw; positivity

theorem last_Dt_mono (K : Cst) (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) (x y : Fin n) : Dt K P s x y ≤ Dt K P t x y :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun u _ _ => by
    split_ifs
    exacts [last_gs_nonneg K P u, le_rfl]

theorem last_Dt_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ Dt K P t x y :=
  sum_nonneg fun u _ => by
    split_ifs
    exacts [last_gs_nonneg K P u, le_rfl]

theorem last_Dt_comm (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : Dt K P t x y = Dt K P t y x := by
  unfold Dt
  rw [Sym2.eq_swap]

theorem last_Dt_sub (K : Cst) (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) (x y : Fin n) :
    Dt K P t x y - Dt K P s x y = ∑ u ∈ Ico s t, if s(x, y) ∈ (P u).free then gs K P u else 0 := by
  unfold Dt
  rw [← sum_range_add_sum_Ico _ h]
  ring

theorem last_clk_mono (K : Cst) (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) (x : Fin n) : clk K P s x ≤ clk K P t x := by
  unfold clk
  have h1 : ((Nt P s x).card : ℝ) ≤ (Nt P t x).card := by exact_mod_cast card_le_card (last_Nt_mono P h x)
  have h2 : ((Ot P t x).card : ℝ) ≤ (Ot P s x).card := by exact_mod_cast card_le_card (last_Ot_anti P h x)
  have h3 : (s : ℝ) ≤ t := by exact_mod_cast h
  gcongr

theorem last_cl_mono (K : Cst) (R : ℕ) (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) (x : Fin n) :
    cl K R P s x ≤ cl K R P t x := by
  unfold cl cellOf
  have := last_clk_mono K P h x
  gcongr

/-! ### What depends only on the turns before `t` -/

section Congr

variable {P P' : Course (Pr n)} {t : ℕ}

theorem last_op_congr (h : ∀ s < t, P s = P' s) : op P t = op P' t := opn_congr h

theorem last_Ot_congr (h : ∀ s < t, P s = P' s) (x : Fin n) : Ot P t x = Ot P' t x := by
  rw [Ot, Ot, last_op_congr h]

theorem last_Nt_congr (h : ∀ s < t, P s = P' s) (x : Fin n) : Nt P t x = Nt P' t x := by
  rw [Nt, Nt, redAt_congr h]

theorem last_clk_congr (K : Cst) (h : ∀ s < t, P s = P' s) (x : Fin n) : clk K P t x = clk K P' t x := by
  rw [clk, clk, last_Ot_congr h, last_Nt_congr h]

theorem last_cl_congr (K : Cst) (R : ℕ) (h : ∀ s < t, P s = P' s) (x : Fin n) : cl K R P t x = cl K R P' t x := by
  rw [cl, cl, last_clk_congr K h]

theorem last_lam_congr (K : Cst) (h : ∀ s < t, P s = P' s) (x : Fin n) : lam K P t x = lam K P' t x := by
  rw [lam, lam, last_Nt_congr h]

theorem last_gs_congr (K : Cst) {s : ℕ} (h : P s = P' s) : gs K P s = gs K P' s := by
  rw [gs, gs, gw, gw, h]

theorem last_Dt_congr (K : Cst) (h : ∀ s < t, P s = P' s) (x y : Fin n) : Dt K P t x y = Dt K P' t x y :=
  sum_congr rfl fun s hs => by
    have := h s (mem_range.1 hs)
    rw [last_gs_congr K this, this]

theorem last_Dij_congr (K : Cst) (R : ℕ) (h : ∀ s < t, P s = P' s) (i j : ℕ) : Dij K R P t i j = Dij K R P' t i j := by
  funext x y
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  have h' : ∀ u < s, P u = P' u := fun u hu => h u (hu.trans hs)
  rw [last_gs_congr K (h s hs), h s hs, last_cl_congr K R h', last_cl_congr K R h']

theorem last_Hi_congr (K : Cst) (R : ℕ) (h : ∀ s < t, P s = P' s) (i : ℕ) : Hi K R P t i = Hi K R P' t i := by
  funext x y
  have : (∃ s < t, s(x, y) ∈ insert (P s).m (P s).cl ∧ cl K R P s x ≤ i) ↔
      ∃ s < t, s(x, y) ∈ insert (P' s).m (P' s).cl ∧ cl K R P' s x ≤ i := by
    refine exists_congr fun s => and_congr_right fun hs => ?_
    rw [h s hs, last_cl_congr K R fun u hu => h u (hu.trans hs)]
  simp only [Hi, this]

theorem last_tau_congr (K : Cst) (R : ℕ) (h : ∀ s < t, P s = P' s) (x : Fin n) (i : ℕ) :
    tau K R P t x i = tau K R P' t x i := by
  have : (range (t + 1)).filter (fun s => cl K R P s x ≤ i) = (range (t + 1)).filter fun s => cl K R P' s x ≤ i :=
    filter_congr fun s hs => by
      rw [last_cl_congr K R fun u hu => h u (hu.trans_le (Nat.lt_succ_iff.1 (mem_range.1 hs)))]
  rw [tau, tau, tauN, tauN, this]

theorem last_cls_congr (K : Cst) (Z : Str) (h : ∀ s < t, P s = P' s) : cls K Z P t = cls K Z P' t := by
  have : ClsOk K Z P t = ClsOk K Z P' t := by
    funext f
    simp only [ClsOk, last_tau_congr K Z.R h, last_Hi_congr K Z.R h, last_Dij_congr K Z.R h]
  unfold cls
  rw [this]

theorem last_clsSet_congr (K : Cst) (Z : Str) (h : ∀ s < t, P s = P' s) (J : Fin Z.M) :
    clsSet K Z P t J = clsSet K Z P' t J := by
  rw [clsSet, clsSet, last_cls_congr K Z h]

theorem last_load_congr (K : Cst) (h : ∀ s < t, P s = P' s) : load K P t = load K P' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    have h1 := ih fun s hs => h s (hs.trans t.lt_succ_self)
    simp only [load, h1, h t t.lt_succ_self]

theorem last_Ou_congr (K : Cst) (h : ∀ s < t, P s = P' s) (x : Fin n) : Ou K P t x = Ou K P' t x := by
  rw [Ou, Ou, last_Ot_congr h, last_load_congr K h]

theorem last_Sfr_congr (K : Cst) {s0 : ℕ} (hs : s0 ≤ t) (h : ∀ s < t, P s = P' s) (x y : Fin n) :
    Sfr K P s0 t x y = Sfr K P' s0 t x y := by
  have h0 : ∀ s < s0, P s = P' s := fun s hs' => h s (hs'.trans_le hs)
  rw [Sfr, Sfr, last_Nt_congr h, last_Ot_congr h0, last_Nt_congr h0, last_Ou_congr K h]

end Congr

/-! ### Functions on the pairs at `x` -/

/-- The function on the pairs that has the value `f k` at `xk` and vanishes outside the pairs at `x`. -/
noncomputable def lastRow (x : Fin n) (f : Fin n → ℝ) (e : Pr n) : ℝ := ∑ k, if e = s(x, k) then f k else 0

theorem lastRow_mk (x : Fin n) (f : Fin n → ℝ) (k : Fin n) : lastRow x f s(x, k) = f k := by
  simp only [lastRow, Sym2.congr_right]
  simp

theorem lastRow_zero {x : Fin n} (f : Fin n → ℝ) {e : Pr n} (h : x ∉ e) : lastRow x f e = 0 :=
  sum_eq_zero fun k _ => ite_eq_right fun h' => h (by rw [h']; exact Sym2.mem_mk_left x k)

theorem lastRow_abs_le (x : Fin n) {f : Fin n → ℝ} (h : ∀ k, |f k| ≤ 1) (e : Pr n) : |lastRow x f e| ≤ 1 := by
  by_cases hx : x ∈ e
  · obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.1 hx
    rw [lastRow_mk]; exact h k
  · rw [lastRow_zero f hx]; simp

theorem lastRow_sum (x : Fin n) (f : Fin n → ℝ) (A : Finset (Pr n)) :
    ∑ e ∈ A, lastRow x f e = ∑ k, if s(x, k) ∈ A then f k else 0 := by
  unfold lastRow
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [sum_ite_eq']

/-- The tests of one row: they vanish before `s0` and outside the pairs at `x`. -/
noncomputable def lastTest (s0 : ℕ) (x : Fin n) (f : Course (Pr n) → ℕ → Fin n → ℝ) : Test (Pr n) :=
  fun P t e => if s0 ≤ t then lastRow x (f P t) e else 0

variable {s0 : ℕ} {x : Fin n} {f : Course (Pr n) → ℕ → Fin n → ℝ} {K : Cst} {P : Course (Pr n)} {T t : ℕ}

theorem lastTest_abs_le (h : ∀ P t k, |f P t k| ≤ 1) (P : Course (Pr n)) (t : ℕ) (e : Pr n) :
    |lastTest s0 x f P t e| ≤ 1 := by
  unfold lastTest
  split_ifs
  · exact lastRow_abs_le x (h P t) e
  · simp

theorem lastTest_adapted (h : ∀ P P' t, s0 ≤ t → (∀ s < t, P s = P' s) → f P t = f P' t) :
    Adapted (lastTest s0 x f) := by
  intro P P' t hP
  funext e
  unfold lastTest
  split_ifs with hs
  · rw [h P P' t hs hP]
  · rfl

theorem lastTest_zero (t : ℕ) (e : Pr n) (h : x ∉ e) : lastTest s0 x f P t e = 0 := by
  unfold lastTest
  split_ifs
  · exact lastRow_zero _ h
  · rfl

theorem last_sum_Ico (G : ℕ → ℝ) (hG : ∀ s < s0, G s = 0) (t : ℕ) : ∑ s ∈ range t, G s = ∑ s ∈ Ico s0 t, G s := by
  refine (sum_subset (fun s hs => mem_range.2 (mem_Ico.1 hs).2) fun s hs hs' => hG s ?_).symm
  simp only [mem_range, mem_Ico, not_and, not_lt] at hs hs'
  by_contra h
  exact absurd (hs' (not_lt.1 h)) (not_le.2 hs)

/-- (`B:C1`) for a test of one row. -/
theorem last_c1 {b : ℝ} (h : CalLe K P (lastTest s0 x f) t b) :
    |∑ s ∈ Ico s0 t, ((∑ k, if s(x, k) ∈ (P s).free then f P s k else 0) -
      (P s).free.card * ∑ k, if (P s).m = s(x, k) then f P s k else 0)| ≤ b := by
  refine le_trans (le_of_eq ?_) h.1
  rw [last_sum_Ico (s0 := s0) _ (fun s hs => by simp [lastTest, not_le.2 hs])]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  simp only [lastTest, ite_eq_left (mem_Ico.1 hs).1, lastRow_sum]
  rfl

/-- (`B:C2`) for a test of one row. -/
theorem last_c2 {b : ℝ} (h : CalLe K P (lastTest s0 x f) t b) :
    |∑ s ∈ Ico s0 t, (gs K P s * (∑ k, if s(x, k) ∈ (P s).free then f P s k else 0) -
      (n : ℝ) / K.q n * ∑ k, if (P s).m = s(x, k) then f P s k else 0)| ≤ b := by
  refine le_trans (le_of_eq ?_) h.2
  rw [last_sum_Ico (s0 := s0) _ (fun s hs => by simp [lastTest, not_le.2 hs])]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  simp only [lastTest, ite_eq_left (mem_Ico.1 hs).1, lastRow_sum]
  rfl

/-- The movement of a test of one row: a monotone part, and jumps in the turns in which `x` is served. -/
theorem last_Vsum (hB : Basic K P T) (hf : ∀ t k, |f P t k| ≤ 1) (a : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ t < T, a t ≤ a (t + 1))
    (h : ∀ t < T, s0 ≤ t → ∀ k, s(x, k) ∈ op P (t + 1) →
      |f P (t + 1) k - f P t k| ≤ a (t + 1) - a t + if x ∈ served K P t then c else 0) (ht : t ≤ T) :
    Vsum (Erdos778.boardEdges n) P (lastTest s0 x f) t ≤ 1 + (a t - a 0) + c * (n / elln n) := by
  have hite : ∀ s, 0 ≤ if x ∈ served K P s then c else 0 := fun s => by split_ifs <;> [exact hc; exact le_rfl]
  have hite' : ∀ s, (0 : ℝ) ≤ if s + 1 = s0 then 1 else 0 := fun s => by split_ifs <;> norm_num
  have hv : ∀ s < t, 0 ≤ a (s + 1) - a s := fun s hs => sub_nonneg.2 (ha s (hs.trans_le ht))
  refine (Vsum_le _ P _ t (fun s => (if s + 1 = s0 then 1 else 0) + (a (s + 1) - a s) +
    if x ∈ served K P s then c else 0) (fun s hs => add_nonneg (add_nonneg (hite' s) (hv s hs)) (hite s)) ?_).trans ?_
  · intro s hs e he
    by_cases hx : x ∈ e
    swap
    · rw [lastTest_zero _ _ hx, lastTest_zero _ _ hx, sub_zero, abs_zero]
      exact add_nonneg (add_nonneg (hite' s) (hv s hs)) (hite s)
    obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.1 hx
    unfold lastTest
    rw [lastRow_mk, lastRow_mk]
    by_cases h1 : s0 ≤ s
    · rw [ite_eq_left h1, ite_eq_left (h1.trans s.le_succ)]
      have := h s (hs.trans_le ht) h1 k he
      linarith [hite' s]
    · rw [ite_eq_right h1]
      by_cases h2 : s0 ≤ s + 1
      · rw [ite_eq_left h2, ite_eq_left (by omega), sub_zero]
        linarith [hf (s + 1) k, hv s hs, hite s]
      · rw [ite_eq_right h2, sub_zero, abs_zero]
        exact add_nonneg (add_nonneg (hite' s) (hv s hs)) (hite s)
  · rw [sum_add_distrib, sum_add_distrib, sum_range_sub a t]
    refine add_le_add (add_le_add ?_ le_rfl) ?_
    · rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      have : #{s ∈ range t | s + 1 = s0} ≤ 1 := card_le_one.2 fun a ha b hb => by
        simp only [mem_filter] at ha hb
        omega
      exact_mod_cast this
    · rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hB.serves x)) hc
      exact_mod_cast card_le_card (filter_subset_filter _ (range_mono ht))

/-- A family of tests with equal weights. -/
noncomputable def lastFamOf (ι : Type) [Fintype ι] (F : ι → Test (Pr n)) (hF : ∀ i P t e, |F i P t e| ≤ 1)
    (hA : ∀ i, Adapted (F i)) : TestFam n where
  ι := ι
  F := F
  w _ := 1 / Fintype.card ι
  w_pos i := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    positivity
  w_sum := by
    rw [sum_const, nsmul_eq_mul, card_univ, mul_one_div]
    exact div_self_le_one _
  bdd := hF
  adapted := hA

end TriangleGame
