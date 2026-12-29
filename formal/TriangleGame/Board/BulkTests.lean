module

public import TriangleGame.Board.NbhTools

/-!
# The tests for the bulk statements (Lemma `B:bulk` of the text)

The three tests, the family, and the bound for their movement.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-! ### The position as a function of the time -/

section Pos

variable {P P' : Course (Pr n)}

theorem nbh_Nt_congr {t : ℕ} (h : ∀ s < t, P s = P' s) (x : Fin n) : Nt P t x = Nt P' t x := by
  unfold Nt
  rw [redAt_congr h]

theorem nbh_Ot_congr {t : ℕ} (h : ∀ s < t, P s = P' s) (x : Fin n) : Ot P t x = Ot P' t x := by
  unfold Ot op
  rw [opn_congr h]

theorem nbh_St_congr (K : Cst) {t : ℕ} (h : ∀ s < t, P s = P' s) (x y : Fin n) : St K P t x y = St K P' t x y := by
  unfold St op
  rw [redAt_congr h, opn_congr h]

theorem nbh_cl_congr (K : Cst) (R : ℕ) {t : ℕ} (h : ∀ s < t, P s = P' s) (x : Fin n) :
    cl K R P t x = cl K R P' t x := by
  unfold cl clk
  rw [nbh_Nt_congr h, nbh_Ot_congr h]

theorem nbh_Nt_mono (P : Course (Pr n)) (x : Fin n) : Monotone fun t => Nt P t x := by
  intro s t h y hy
  simp only [Nt, Nb, mem_filter, mem_univ, true_and] at hy ⊢
  exact image_subset_image (range_subset_range.2 h) hy

theorem nbh_Ot_anti (P : Course (Pr n)) (x : Fin n) : Antitone fun t => Ot P t x := by
  intro s t h y hy
  simp only [Ot, Nb, mem_filter, mem_univ, true_and] at hy ⊢
  exact nbh_op_anti h hy

theorem nbh_clk_mono (K : Cst) (P : Course (Pr n)) (x : Fin n) : Monotone fun t => clk K P t x := by
  intro s t h
  have h1 : ((Nt P s x).card : ℝ) ≤ (Nt P t x).card := by exact_mod_cast card_le_card (nbh_Nt_mono P x h)
  have h2 : ((Ot P t x).card : ℝ) ≤ (Ot P s x).card := by exact_mod_cast card_le_card (nbh_Ot_anti P x h)
  have h3 : (s : ℝ) ≤ t := by exact_mod_cast h
  simp only [clk]
  gcongr

theorem nbh_cl_mono (K : Cst) (R : ℕ) (P : Course (Pr n)) (x : Fin n) : Monotone fun t => cl K R P t x := by
  intro s t h
  have := nbh_clk_mono K P x h
  simp only [cl, cellOf]
  gcongr

/-- All cells that occur have a number up to this one. -/
noncomputable def bulkM (K : Cst) (R : ℕ) : ℕ := max 1 ⌈R * K.T₁⌉₊

theorem cl_le_bulkM {K : Cst} {R T : ℕ} (hB : Basic0 K P T) {t : ℕ} (ht : t ≤ T) (x : Fin n) :
    cl K R P t x ≤ bulkM K R := by
  have := hB.clk_le t ht x
  unfold cl cellOf bulkM
  gcongr

end Pos

/-! ### Indicators that change rarely -/

/-- The indicator that a clock is in the cell `i`. -/
noncomputable def cellInd (K : Cst) (R i : ℕ) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : ℝ :=
  if cl K R P t x = i then 1 else 0

theorem nbh_anti_sum (p : ℕ → Prop) [DecidablePred p] (hp : ∀ s, p (s + 1) → p s) (T : ℕ) :
    ∑ s ∈ range T, |(if p (s + 1) then (1 : ℝ) else 0) - if p s then 1 else 0| ≤ 1 := by
  have h : ∀ s, |(if p (s + 1) then (1 : ℝ) else 0) - if p s then 1 else 0| =
      (if p s then 1 else 0) - if p (s + 1) then 1 else 0 := by
    intro s
    have := hp s
    by_cases h1 : p s <;> by_cases h2 : p (s + 1) <;> simp_all
  rw [sum_congr rfl fun s _ => h s, sum_range_sub' fun s => if p s then (1 : ℝ) else 0]
  split_ifs <;> norm_num

/-- A clock enters a cell once and leaves it once. -/
theorem cellInd_sum (K : Cst) (R i : ℕ) (P : Course (Pr n)) (x : Fin n) (T : ℕ) :
    ∑ s ∈ range T, |cellInd K R i P (s + 1) x - cellInd K R i P s x| ≤ 2 := by
  have hm : ∀ s, cl K R P s x ≤ cl K R P (s + 1) x := fun s => nbh_cl_mono K R P x s.le_succ
  have h1 := nbh_anti_sum (fun s => cl K R P s x ≤ i) (fun s h => (hm s).trans h) T
  have h2 := nbh_anti_sum (fun s => cl K R P s x < i) (fun s h => (hm s).trans_lt h) T
  have e : ∀ s, cellInd K R i P s x = (if cl K R P s x ≤ i then 1 else 0) - if cl K R P s x < i then 1 else 0 := by
    intro s
    unfold cellInd
    rcases lt_trichotomy (cl K R P s x) i with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [h.ne', not_le.2 h, not_lt.2 h.le]
  refine le_trans ?_ ((add_le_add h1 h2).trans (by norm_num))
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [e, e, sub_sub_sub_comm]
  exact abs_sub _ _

/-! ### The tests -/

/-- The part of the three tests that depends on both vertices of the pair. -/
noncomputable def bulkH (K : Cst) (R : ℕ) (Y : Finset (Fin n)) (j : ℕ) (c : Fin 3) (P : Course (Pr n)) (t : ℕ)
    (x y : Fin n) : ℝ :=
  if c = 0 then (if y ∈ Y then 1 else 0) * cellInd K R j P t y else
  if c = 1 then (if y ∈ Y then 1 else 0) * (cellInd K R j P t y * (1 - min 1 (St K P t x y))) else
    min 1 (((Nt P t y ∩ Ot P t x ∩ Y).card : ℝ) / (K.Λ * K.q n))

/-- The function of ordered pairs that gives the tests. -/
noncomputable def bulkG (K : Cst) (R : ℕ) (X Y : Finset (Fin n)) (s₀ i j : ℕ) (c : Fin 3) (P : Course (Pr n)) (t : ℕ)
    (x y : Fin n) : ℝ :=
  (if x ∈ X then 1 else 0) * ((if t < s₀ then 1 else 0) * (cellInd K R i P t x * bulkH K R Y j c P t x y))

theorem nbh_abs_mul_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

theorem nbh_abs_mul_sub_le {a a' b b' : ℝ} (ha : |a| ≤ 1) (hb : |b'| ≤ 1) :
    |a' * b' - a * b| ≤ |a' - a| + |b' - b| := by
  have e : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_right (abs_nonneg _) hb
  · exact mul_le_of_le_one_left (abs_nonneg _) ha

theorem nbh_abs_ite (p : Prop) [Decidable p] : |if p then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> simp

theorem nbh_Λq_nonneg (K : Cst) (n : ℕ) : 0 ≤ K.Λ * K.q n := by
  have := nbh_C₀_pos K
  unfold Cst.Λ
  positivity

theorem nbh_St_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : 0 ≤ St K P t x y := by
  unfold St
  positivity

theorem nbh_abs_St (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : |1 - min 1 (St K P t x y)| ≤ 1 := by
  have h1 := nbh_St_nonneg K P t x y
  have h2 : 0 ≤ min 1 (St K P t x y) := le_min zero_le_one h1
  have h3 := min_le_left 1 (St K P t x y)
  rw [abs_le]
  constructor <;> linarith

theorem abs_bulkH_le (K : Cst) (R : ℕ) (Y : Finset (Fin n)) (j : ℕ) (c : Fin 3) (P : Course (Pr n)) (t : ℕ)
    (x y : Fin n) : |bulkH K R Y j c P t x y| ≤ 1 := by
  unfold bulkH
  split_ifs
  · exact nbh_abs_mul_le (by simp) (nbh_abs_ite _)
  · simp
  · exact nbh_abs_mul_le (by simp) (nbh_abs_mul_le (nbh_abs_ite _) (nbh_abs_St ..))
  · simp
  · have h : 0 ≤ ((Nt P t y ∩ Ot P t x ∩ Y).card : ℝ) / (K.Λ * K.q n) :=
      div_nonneg (Nat.cast_nonneg _) (nbh_Λq_nonneg K n)
    rw [abs_of_nonneg (le_min zero_le_one h)]
    exact min_le_left _ _

theorem abs_bulkG_le (K : Cst) (R : ℕ) (X Y : Finset (Fin n)) (s₀ i j : ℕ) (c : Fin 3) (P : Course (Pr n)) (t : ℕ)
    (x y : Fin n) : |bulkG K R X Y s₀ i j c P t x y| ≤ 1 :=
  nbh_abs_mul_le (nbh_abs_ite _) (nbh_abs_mul_le (nbh_abs_ite _) (nbh_abs_mul_le (nbh_abs_ite _) (abs_bulkH_le ..)))

theorem bulkG_congr (K : Cst) (R : ℕ) (X Y : Finset (Fin n)) (s₀ i j : ℕ) (c : Fin 3) {P P' : Course (Pr n)} {t : ℕ}
    (h : ∀ s < t, P s = P' s) : bulkG K R X Y s₀ i j c P t = bulkG K R X Y s₀ i j c P' t := by
  funext x y
  simp only [bulkG, bulkH, cellInd, nbh_cl_congr K R h, nbh_St_congr K h, nbh_Nt_congr h, nbh_Ot_congr h]

/-! ### The movement -/

theorem nbh_card_sub_le {α : Type*} [DecidableEq α] {A B : Finset α} (Y : Finset α) {c : ℝ}
    (h1 : ((A \ B).card : ℝ) ≤ c) (h2 : ((B \ A).card : ℝ) ≤ c) : |((B ∩ Y).card : ℝ) - (A ∩ Y).card| ≤ c := by
  have key : ∀ A B : Finset α, ((A ∩ Y).card : ℝ) ≤ (A \ B).card + (B ∩ Y).card := by
    intro A B
    have : A ∩ Y ⊆ (A \ B) ∪ (B ∩ Y) := by
      intro a ha
      simp only [mem_inter, mem_union, mem_sdiff] at ha ⊢
      tauto
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have h3 := key A B
  have h4 := key B A
  rw [abs_le]
  constructor <;> linarith

section Move

variable {K : Cst} {P : Course (Pr n)} {T : ℕ}

/-- Lemma `B:load`(b) of the text, inside a set `Y`. -/
theorem nbh_threat_move (hB : Basic K P T) (h1 : 1 ≤ Real.log n) (h2 : Real.log n ^ 2 ≤ K.q n) {t : ℕ} (ht : t < T)
    {x y : Fin n} (h : s(x, y) ∈ op P (t + 1)) (Y : Finset (Fin n)) :
    |((Nt P (t + 1) y ∩ Ot P (t + 1) x ∩ Y).card : ℝ) - (Nt P t y ∩ Ot P t x ∩ Y).card| ≤
      3 * K.q n / Real.log n ^ 2 := by
  refine nbh_card_sub_le Y (hB.move t ht x y h) ((Nat.cast_le_one.2 (hB.move' t ht x y)).trans ?_)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem nbh_St_move (hB : Basic K P T) (h1 : 1 ≤ Real.log n) (h2 : Real.log n ^ 2 ≤ K.q n) {t : ℕ} (ht : t < T)
    {x y : Fin n} (h : s(x, y) ∈ op P (t + 1)) : |St K P (t + 1) x y - St K P t x y| ≤ 6 / Real.log n ^ 2 := by
  have hq : (0 : ℝ) < K.q n := lt_of_lt_of_le (by positivity) h2
  have h3 := nbh_threat_move hB h1 h2 ht h univ
  have h4 := nbh_threat_move hB h1 h2 ht (Sym2.eq_swap ▸ h) univ
  simp only [inter_univ] at h3 h4
  have e : ∀ s, St K P s x y = (((Nt P s x ∩ Ot P s y).card : ℝ) + (Nt P s y ∩ Ot P s x).card) / K.q n := by
    intro s
    simp only [St, Sc, Nt, Ot, Nat.cast_add]
  rw [e, e, ← sub_div, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  have h5 : 6 / Real.log n ^ 2 * K.q n = 3 * K.q n / Real.log n ^ 2 + 3 * K.q n / Real.log n ^ 2 := by ring
  rw [h5]
  have h3 := abs_le.1 h3
  have h4 := abs_le.1 h4
  rw [abs_le]
  constructor <;> linarith

/-- The bound for the movement in turn `t` that does not come from the indicators. -/
noncomputable def bulkκ (K : Cst) (n : ℕ) : ℝ := (6 + 3 / K.Λ) / Real.log n ^ 2

theorem bulkκ_nonneg (K : Cst) (n : ℕ) : 0 ≤ bulkκ K n := by
  have := nbh_C₀_pos K
  unfold bulkκ Cst.Λ
  positivity

theorem nbh_min_sub_le (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| :=
  (abs_min_sub_min_le_max 1 a 1 b).trans (by simp)

theorem bulkH_move (R : ℕ) (Y : Finset (Fin n)) (j : ℕ) (c : Fin 3) (hB : Basic K P T) (h1 : 1 ≤ Real.log n)
    (h2 : Real.log n ^ 2 ≤ K.q n) {t : ℕ} (ht : t < T) {x y : Fin n} (h : s(x, y) ∈ op P (t + 1)) :
    |bulkH K R Y j c P (t + 1) x y - bulkH K R Y j c P t x y| ≤
      |cellInd K R j P (t + 1) y - cellInd K R j P t y| + bulkκ K n := by
  have hκ := bulkκ_nonneg K n
  have hC := nbh_C₀_pos K
  have hΛ : 0 < K.Λ := by unfold Cst.Λ; positivity
  have hq : (0 : ℝ) < K.q n := lt_of_lt_of_le (by positivity) h2
  have a0 := abs_nonneg (cellInd K R j P (t + 1) y - cellInd K R j P t y)
  have hk1 : 6 / Real.log n ^ 2 ≤ bulkκ K n := by
    unfold bulkκ
    gcongr
    have : 0 ≤ 3 / K.Λ := by positivity
    linarith
  unfold bulkH
  split_ifs
  · rw [one_mul, one_mul]
    linarith
  · simp only [zero_mul, sub_self, abs_zero]
    positivity
  · rw [one_mul, one_mul]
    refine (nbh_abs_mul_sub_le (nbh_abs_ite _) (nbh_abs_St ..)).trans (add_le_add le_rfl ?_)
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact ((nbh_min_sub_le _ _).trans (nbh_St_move hB h1 h2 ht h)).trans hk1
  · simp only [zero_mul, sub_self, abs_zero]
    positivity
  · refine ((nbh_min_sub_le _ _).trans ?_).trans (le_add_of_nonneg_left a0)
    rw [← sub_div, abs_div, abs_of_pos (mul_pos hΛ hq), div_le_iff₀ (mul_pos hΛ hq)]
    refine (nbh_threat_move hB h1 h2 ht h Y).trans ?_
    have e : bulkκ K n * (K.Λ * K.q n) = 6 * K.Λ * K.q n / Real.log n ^ 2 + 3 * K.q n / Real.log n ^ 2 := by
      unfold bulkκ
      field_simp
    rw [e]
    have : 0 ≤ 6 * K.Λ * K.q n / Real.log n ^ 2 := by positivity
    linarith

/-- `V_F` for the tests of this file. -/
theorem bulk_vsum {R : ℕ} {X Y : Finset (Fin n)} {s₀ i j : ℕ} {c : Fin 3} (hB : Basic K P T) (h1 : 1 ≤ Real.log n)
    (h2 : Real.log n ^ 2 ≤ K.q n) (hn : 1 ≤ n) {F : Test (Pr n)}
    (hF : ∀ s, F P s = nbhSym (bulkG K R X Y s₀ i j c P s)) :
    Vsum (Erdos778.boardEdges n) P F T ≤ (5 + K.C₀ * (6 + 3 / K.Λ)) * n * K.q n / Real.log n ^ 2 := by
  have hκ := bulkκ_nonneg K n
  have hq : (0 : ℝ) < K.q n := lt_of_lt_of_le (by positivity) h2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : (0 : ℝ) < Real.log n ^ 2 := by positivity
  refine (Vsum_le _ P F T (fun s => |(if s + 1 < s₀ then (1 : ℝ) else 0) - if s < s₀ then 1 else 0| +
    (∑ x, |cellInd K R i P (s + 1) x - cellInd K R i P s x| +
    (∑ y, |cellInd K R j P (s + 1) y - cellInd K R j P s y| + bulkκ K n))) (fun s _ => by positivity) ?_).trans ?_
  · intro s hs e he
    have key : ∀ x y, s(x, y) ∈ op P (s + 1) →
        |bulkG K R X Y s₀ i j c P (s + 1) x y - bulkG K R X Y s₀ i j c P s x y| ≤
        |(if s + 1 < s₀ then (1 : ℝ) else 0) - if s < s₀ then 1 else 0| +
        (∑ x, |cellInd K R i P (s + 1) x - cellInd K R i P s x| +
        (∑ y, |cellInd K R j P (s + 1) y - cellInd K R j P s y| + bulkκ K n)) := by
      intro x y hxy
      have a1 := single_le_sum (f := fun x => |cellInd K R i P (s + 1) x - cellInd K R i P s x|)
        (fun _ _ => abs_nonneg _) (mem_univ x)
      have a2 := single_le_sum (f := fun x => |cellInd K R j P (s + 1) x - cellInd K R j P s x|)
        (fun _ _ => abs_nonneg _) (mem_univ y)
      unfold bulkG
      rw [← mul_sub, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (nbh_abs_ite _)).trans ?_
      refine (nbh_abs_mul_sub_le (nbh_abs_ite _)
        (nbh_abs_mul_le (nbh_abs_ite _) (abs_bulkH_le ..))).trans (add_le_add le_rfl ?_)
      refine (nbh_abs_mul_sub_le (nbh_abs_ite _) (abs_bulkH_le ..)).trans (add_le_add a1 ?_)
      exact (bulkH_move R Y j c hB h1 h2 hs hxy).trans (add_le_add a2 le_rfl)
    rw [hF, hF]
    induction e using Sym2.ind with
    | _ x y => exact nbhSym_sub_le (key x y he) (key y x (Sym2.eq_swap ▸ he))
  · have b0 := nbh_anti_sum (fun s => s < s₀) (fun s h => by omega) T
    have b1 : ∀ i, ∑ s ∈ range T, ∑ x, |cellInd K R i P (s + 1) x - cellInd K R i P s x| ≤ n * 2 := by
      intro i
      rw [sum_comm]
      refine (sum_le_card_nsmul univ _ 2 fun x _ => cellInd_sum K R i P x T).trans (by simp)
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have b2 : (T : ℝ) * bulkκ K n ≤ K.C₀ * n * K.q n * bulkκ K n := mul_le_mul_of_nonneg_right hB.turns hκ
    have b3 : (5 + K.C₀ * (6 + 3 / K.Λ)) * n * K.q n / Real.log n ^ 2 =
        5 * n * (K.q n / Real.log n ^ 2) + K.C₀ * n * K.q n * bulkκ K n := by
      unfold bulkκ
      ring
    have b4 : 1 ≤ K.q n / Real.log n ^ 2 := by rwa [one_le_div hl]
    have b5 : (5 * n : ℝ) * 1 ≤ 5 * n * (K.q n / Real.log n ^ 2) := by gcongr
    rw [b3]
    linarith [b1 i, b1 j]

end Move

/-! ### The family -/

/-- The parameters of the tests: the kind, the sets `X` and `Y`, the time `s`, the two cells. -/
abbrev BulkPar (n M : ℕ) := Fin 3 × Finset (Fin n) × Finset (Fin n) × Fin (n ^ 2 + 1) × Fin (M + 1) × Fin (M + 1)

/-- The tests for the parameters `p`. -/
noncomputable def bulkTest (K : Cst) (R M : ℕ) (p : BulkPar n M) : Test (Pr n) := fun P s =>
  nbhSym (bulkG K R p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 p.1 P s)

/-- The family of the tests. -/
noncomputable def bulkFam (K : Cst) (R n : ℕ) : TestFam n :=
  nbhFam (BulkPar n (bulkM K R)) (bulkTest K R (bulkM K R)) (fun _ P s => abs_nbhSym_le (abs_bulkG_le _ _ _ _ _ _ _ _ P s))
    fun _ _ _ _ h => congrArg nbhSym (bulkG_congr _ _ _ _ _ _ _ _ h)

theorem bulk_card_log {n M : ℕ} (hn : 3 ≤ n) (hM : M + 1 ≤ n) :
    Real.log (Fintype.card (BulkPar n M)) ≤ 8 * n * Real.log n := by
  have h1 : Fintype.card (BulkPar n M) = 3 * (2 ^ n * (2 ^ n * ((n ^ 2 + 1) * ((M + 1) * (M + 1))))) := by simp
  have h2 : 3 * (2 ^ n * (2 ^ n * ((n ^ 2 + 1) * ((M + 1) * (M + 1))))) ≤ n ^ (8 * n) := by
    have h3 : n ^ 2 + 1 ≤ n ^ 3 := by nlinarith [mul_le_mul hn hn (by norm_num) (by omega)]
    calc 3 * (2 ^ n * (2 ^ n * ((n ^ 2 + 1) * ((M + 1) * (M + 1)))))
        ≤ n * (n ^ n * (n ^ n * (n ^ 3 * (n * n)))) := by gcongr <;> omega
      _ = n ^ (2 * n + 6) := by ring
      _ ≤ n ^ (8 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc Real.log (Fintype.card (BulkPar n M)) ≤ Real.log ((n : ℝ) ^ (8 * n)) := by
        refine Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) ?_
        rw [h1]
        exact_mod_cast h2
    _ = 8 * n * Real.log n := by
        rw [Real.log_pow]
        push_cast
        ring

/-- The calibration for the tests of the family. -/
theorem bulk_calLe (K : Cst) (R : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N₀, ∀ n ≥ N₀, 1 ≤ n ∧
    ∀ (P : Course (Pr n)) (T : ℕ), Basic K P T → (bulkFam K R n).Cal K P T →
      ∀ (X Y : Finset (Fin n)), ∀ s₀ ≤ T, ∀ i ≤ bulkM K R, ∀ j ≤ bulkM K R, ∀ c,
        ∃ F : Test (Pr n), (∀ s, F P s = nbhSym (bulkG K R X Y s₀ i j c P s)) ∧ CalLe K P F T (ε * n ^ 2) := by
  have hC := nbh_C₀_pos K
  have hΛ : 0 < K.Λ := by unfold Cst.Λ; positivity
  obtain ⟨N₁, h₁⟩ := cal_bulk K (8 + K.C₀ * (6 + 3 / K.Λ)) hε
  obtain ⟨N₂, h₂⟩ := nbh_log_sq_le K
  refine ⟨max (max N₁ N₂) (max 3 (bulkM K R + 1)), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 3 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn4 : bulkM K R + 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hl1, hl2⟩ := h₂ n hn2
  refine ⟨by omega, fun P T hB hc X Y s₀ hs i hi j hj c => ?_⟩
  have hT := hB.turns'
  have hA : 0 ≤ K.C₀ * (6 + 3 / K.Λ) := by positivity
  let p : BulkPar n (bulkM K R) := (c, X, Y, ⟨s₀, by omega⟩, ⟨i, by omega⟩, ⟨j, by omega⟩)
  have hF : ∀ s, bulkTest K R (bulkM K R) p P s = nbhSym (bulkG K R X Y s₀ i j c P s) := fun s => rfl
  refine ⟨bulkTest K R (bulkM K R) p, hF, ?_⟩
  refine h₁ n hn1 P T hB.toBasic0 _ ((bulkFam K R n).w p) ((bulkFam K R n).w_pos p)
    (fun s e => (bulkFam K R n).bdd p P s e) ?_ T le_rfl ((bulk_vsum hB hl1 hl2 (by omega) hF).trans ?_) (hc p T le_rfl)
  · change Real.log (1 / (1 / (Fintype.card (BulkPar n (bulkM K R)) : ℝ))) ≤ _
    rw [one_div_one_div]
    refine (bulk_card_log hn3 hn4).trans ?_
    gcongr
    linarith
  · gcongr
    norm_num

end TriangleGame
