module

public import TriangleGame.Board.Flags
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Weak regularity with several kernels and a start partition (Lemma `l:fk` of `part2/finite.tex`)

A partition of `V` is given by a map `f` from `V` to a finite type; its classes are the fibres. The proof is the usual
one: if the cut norm is large for the sets `X`, `Y`, divide all classes by `X` and by `Y`; this increases the energy.
-/

@[expose] public section

open Finset

namespace TriangleGame

section OneVariable

variable {V α β : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]

/-- The average of `w` over the class of `x` in the partition `f`. -/
noncomputable def fkA (f : V → α) (w : V → ℝ) (x : V) : ℝ :=
  (∑ x' ∈ univ.filter fun x' => f x' = f x, w x') / (univ.filter fun x' => f x' = f x).card

theorem fkA_congr (f : V → α) (w : V → ℝ) {x x' : V} (h : f x = f x') : fkA f w x = fkA f w x' := by
  simp only [fkA, h]

/-- Averaging does not change the sum against a function that is constant on the classes. -/
theorem fkA_sum_mul (f : V → α) (w u : V → ℝ) (hu : ∀ x x', f x = f x' → u x = u x') :
    ∑ x, fkA f w x * u x = ∑ x, w x * u x := by
  have h1 : ∀ x, fkA f w x * u x =
      ∑ x', if f x' = f x then w x' * (u x' / (univ.filter fun y => f y = f x').card) else 0 := by
    intro x
    rw [fkA, sum_div, sum_mul, sum_filter]
    refine sum_congr rfl fun x' _ => ?_
    split_ifs with h
    · rw [hu x' x h, h]; ring
    · rfl
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h2 : (univ.filter fun x => f x' = f x) = univ.filter fun y => f y = f x' := by
    ext y; simp [eq_comm]
  have h3 : ((univ.filter fun y => f y = f x').card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.2 ⟨x', by simp⟩).ne'
  rw [h2]
  field_simp

variable {f : V → α} {g : V → β}

/-- The increment of the energy, if the partition `g` is finer than `f`. -/
theorem fkA_energy (w : V → ℝ) (h : ∀ x x', g x = g x' → f x = f x') :
    ∑ x, (fkA g w x - fkA f w x) ^ 2 = ∑ x, fkA g w x ^ 2 - ∑ x, fkA f w x ^ 2 := by
  have h1 := fkA_sum_mul g w (fkA f w) fun x x' hx => fkA_congr f w (h x x' hx)
  have h2 := fkA_sum_mul f w (fkA f w) fun x x' hx => fkA_congr f w hx
  have h3 : ∑ x, (fkA g w x - fkA f w x) ^ 2 =
      ∑ x, fkA g w x ^ 2 - 2 * ∑ x, fkA g w x * fkA f w x + ∑ x, fkA f w x * fkA f w x := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have h4 : ∑ x, fkA f w x ^ 2 = ∑ x, fkA f w x * fkA f w x := sum_congr rfl fun x _ => by ring
  rw [h3, h4, h1, h2]
  ring

theorem fkA_energy_mono (w : V → ℝ) (h : ∀ x x', g x = g x' → f x = f x') :
    ∑ x, fkA f w x ^ 2 ≤ ∑ x, fkA g w x ^ 2 := by
  have h1 := fkA_energy w h
  have h2 : 0 ≤ ∑ x, (fkA g w x - fkA f w x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The step of the energy increment: a set `S` that is a union of classes of `g`. -/
theorem fkA_step (w : V → ℝ) (h : ∀ x x', g x = g x' → f x = f x') (S : Finset V)
    (hS : ∀ x x', g x = g x' → (x ∈ S ↔ x' ∈ S)) :
    (∑ x ∈ S, (w x - fkA f w x)) ^ 2 ≤ Fintype.card V * (∑ x, fkA g w x ^ 2 - ∑ x, fkA f w x ^ 2) := by
  classical
  have h1 := fkA_sum_mul g w (fun x => if x ∈ S then 1 else 0) fun x x' hx => by simp only [hS x x' hx]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter] at h1
  rw [sum_sub_distrib, ← h1, ← sum_sub_distrib, ← fkA_energy w h]
  refine (sq_sum_le_card_mul_sum_sq (s := S) (f := fun x => fkA g w x - fkA f w x)).trans ?_
  refine mul_le_mul (by exact_mod_cast card_le_univ S) ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _

theorem fkA_nonneg {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) (x : V) : 0 ≤ fkA f w x :=
  div_nonneg (sum_nonneg fun _ _ => hw _) (by positivity)

theorem fkA_le_one {w : V → ℝ} (hw : ∀ x, w x ≤ 1) (x : V) : fkA f w x ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact (sum_le_sum fun _ _ => hw _).trans (by simp)

theorem fkA_energy_le {w : V → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ 1) :
    ∑ x, fkA f w x ^ 2 ≤ Fintype.card V := by
  refine (sum_le_sum fun x _ => pow_le_one₀ (fkA_nonneg (f := f) hw0 x) (fkA_le_one hw x)).trans ?_
  simp

end OneVariable

variable {n : ℕ}

/-- The average over the products of classes is an average over the classes of the partition of the pairs. -/
theorem fkA_eq_avgK {M : ℕ} (f : Fin n → Fin M) (W : Fin n → Fin n → ℝ) (x y : Fin n) :
    fkA (fun p : Fin n × Fin n => (f p.1, f p.2)) (fun p => W p.1 p.2) (x, y) = avgK f W x y := by
  have h : (univ.filter fun p : Fin n × Fin n => (f p.1, f p.2) = (f x, f y)) = clsOf f x ×ˢ clsOf f y := by
    ext p; simp [clsOf]
  rw [fkA, avgK, h, sum_product, card_product]
  push_cast
  rfl

/-- The energy of the partition of the pairs that belongs to `f`, summed over all kernels. -/
noncomputable def fkE {ι α : Type*} [Fintype ι] [DecidableEq α] (W : ι → Fin n → Fin n → ℝ) (f : Fin n → α) : ℝ :=
  ∑ a, ∑ p : Fin n × Fin n, fkA (fun p : Fin n × Fin n => (f p.1, f p.2)) (fun p => W a p.1 p.2) p ^ 2

/-- One step: if the inequality fails for `W a`, `X`, `Y`, then divide all classes by `X` and by `Y`. -/
theorem fkE_step {ι α : Type*} [Fintype ι] [DecidableEq α] (W : ι → Fin n → Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (f : Fin n → α) (a : ι) (X Y : Finset (Fin n)) (h : γ * n ^ 2 < |∑ x ∈ X, ∑ y ∈ Y, (W a x y -
      fkA (fun p : Fin n × Fin n => (f p.1, f p.2)) (fun p => W a p.1 p.2) (x, y))|) :
    fkE W f + γ ^ 2 * n ^ 2 < fkE W fun x => (f x, decide (x ∈ X), decide (x ∈ Y)) := by
  classical
  set g : Fin n → α × Bool × Bool := fun x => (f x, decide (x ∈ X), decide (x ∈ Y)) with hg
  have hgf : ∀ p p' : Fin n × Fin n, (g p.1, g p.2) = (g p'.1, g p'.2) → (f p.1, f p.2) = (f p'.1, f p'.2) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hp
    simp only [hg, Prod.mk.injEq] at hp ⊢
    exact ⟨hp.1.1, hp.2.1⟩
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      have : X = ∅ := eq_empty_of_isEmpty X
      simp [this] at h
    · exact_mod_cast hn
  have h1 := fkA_step (f := fun p : Fin n × Fin n => (f p.1, f p.2)) (g := fun p : Fin n × Fin n => (g p.1, g p.2))
    (fun p => W a p.1 p.2) hgf (X ×ˢ Y) (by
      rintro ⟨x, y⟩ ⟨x', y'⟩ hp
      simp only [hg, Prod.mk.injEq, decide_eq_decide] at hp
      simp only [mem_product, hp.1.2.1, hp.2.2.2])
  rw [sum_product, ← sq_abs, Fintype.card_prod, Fintype.card_fin] at h1
  have h2 : (γ * n ^ 2) ^ 2 < n ^ 2 * (∑ p : Fin n × Fin n,
      fkA (fun p : Fin n × Fin n => (g p.1, g p.2)) (fun p => W a p.1 p.2) p ^ 2 - ∑ p : Fin n × Fin n,
      fkA (fun p : Fin n × Fin n => (f p.1, f p.2)) (fun p => W a p.1 p.2) p ^ 2) := by
    refine (pow_lt_pow_left₀ h (by positivity) two_ne_zero).trans_le (h1.trans (le_of_eq ?_))
    push_cast; ring
  have h3 : γ ^ 2 * n ^ 2 < ∑ p : Fin n × Fin n,
      fkA (fun p : Fin n × Fin n => (g p.1, g p.2)) (fun p => W a p.1 p.2) p ^ 2 - ∑ p : Fin n × Fin n,
      fkA (fun p : Fin n × Fin n => (f p.1, f p.2)) (fun p => W a p.1 p.2) p ^ 2 := by
    have h4 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    refine lt_of_mul_lt_mul_left (lt_of_eq_of_lt ?_ h2) h4.le
    ring
  have h5 : ∑ b, ∑ p : Fin n × Fin n, (fkA (fun p : Fin n × Fin n => (g p.1, g p.2)) (fun p => W b p.1 p.2) p ^ 2 -
      fkA (fun p : Fin n × Fin n => (f p.1, f p.2)) (fun p => W b p.1 p.2) p ^ 2) = fkE W g - fkE W f := by
    simp only [fkE, sum_sub_distrib]
  have h6 := single_le_sum (f := fun b => ∑ p : Fin n × Fin n,
      (fkA (fun p : Fin n × Fin n => (g p.1, g p.2)) (fun p => W b p.1 p.2) p ^ 2 -
      fkA (fun p : Fin n × Fin n => (f p.1, f p.2)) (fun p => W b p.1 p.2) p ^ 2)) (fun b _ => by
        have := fkA_energy_mono (fun p : Fin n × Fin n => W b p.1 p.2) hgf
        simp only [sum_sub_distrib]
        linarith) (mem_univ a)
  rw [h5] at h6
  simp only [sum_sub_distrib] at h6
  linarith

theorem fkE_le {ι α : Type*} [Fintype ι] [DecidableEq α] (W : ι → Fin n → Fin n → ℝ) (h0 : ∀ a x y, 0 ≤ W a x y)
    (h1 : ∀ a x y, W a x y ≤ 1) (f : Fin n → α) : fkE W f ≤ Fintype.card ι * n ^ 2 := by
  refine (sum_le_sum fun a _ => fkA_energy_le (fun p => h0 a p.1 p.2) fun p => h1 a p.1 p.2).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

/-- The induction for Lemma `l:fk`: `k` bounds the number of the steps that are still possible. -/
theorem fk_induction {ι : Type*} [Fintype ι] (W : ι → Fin n → Fin n → ℝ) (h0 : ∀ a x y, 0 ≤ W a x y)
    (h1 : ∀ a x y, W a x y ≤ 1) {γ : ℝ} (hγ : 0 < γ) : ∀ (k : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (f : Fin n → α), (Fintype.card ι * n ^ 2 : ℝ) ≤ fkE W f + k * (γ ^ 2 * n ^ 2) →
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (g : Fin n → β), Fintype.card β ≤ Fintype.card α * 4 ^ k ∧
      (∀ x x', g x = g x' → f x = f x') ∧
      ∀ a, ∀ X Y : Finset (Fin n), |∑ x ∈ X, ∑ y ∈ Y, (W a x y -
        fkA (fun p : Fin n × Fin n => (g p.1, g p.2)) (fun p => W a p.1 p.2) (x, y))| ≤ γ * n ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro α _ _ f hf
    refine ⟨α, inferInstance, inferInstance, f, by simp, fun _ _ h => h, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨a, X, Y, hXY⟩ := hcon
    have h2 := fkE_step W hγ f a X Y hXY
    have h3 := fkE_le W h0 h1 fun x => (f x, decide (x ∈ X), decide (x ∈ Y))
    have h4 : 0 ≤ γ ^ 2 * (n : ℝ) ^ 2 := by positivity
    push_cast at hf
    linarith
  | succ k ih =>
    intro α _ _ f hf
    by_cases hcon : ∀ a, ∀ X Y : Finset (Fin n), |∑ x ∈ X, ∑ y ∈ Y, (W a x y -
        fkA (fun p : Fin n × Fin n => (f p.1, f p.2)) (fun p => W a p.1 p.2) (x, y))| ≤ γ * n ^ 2
    · exact ⟨α, inferInstance, inferInstance, f, Nat.le_mul_of_pos_right _ (by positivity), fun _ _ h => h, hcon⟩
    push Not at hcon
    obtain ⟨a, X, Y, hXY⟩ := hcon
    have h2 := fkE_step W hγ f a X Y hXY
    obtain ⟨β, i1, i2, g, hg1, hg2, hg3⟩ := ih (α × Bool × Bool) (fun x => (f x, decide (x ∈ X), decide (x ∈ Y))) (by
      push_cast at hf
      linarith)
    refine ⟨β, i1, i2, g, hg1.trans (le_of_eq ?_), fun x x' hx => (Prod.mk.inj (hg2 x x' hx)).1, hg3⟩
    simp only [Fintype.card_prod, Fintype.card_bool, pow_succ]
    ring

/-- Lemma `l:fk` (weak regularity): `m` kernels with values in `[0,1]`, a start partition into at most `M₀` classes.
The number `M` of the classes depends only on `m`, `M₀` and `γ`. -/
theorem fk_partition (m M₀ : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∃ M > 0, ∀ (n : ℕ) (ι : Type) [Fintype ι],
    Fintype.card ι ≤ m → ∀ W : ι → Fin n → Fin n → ℝ, (∀ a x y, 0 ≤ W a x y) → (∀ a x y, W a x y ≤ 1) →
      ∀ (α : Type) [Fintype α], Fintype.card α ≤ M₀ → ∀ f : Fin n → α,
        ∃ g : Fin n → Fin M, (∀ x x', g x = g x' → f x = f x') ∧ ∀ a, CutLe γ (W a) (avgK g (W a)) := by
  classical
  refine ⟨M₀ * 4 ^ ⌈m / γ ^ 2⌉₊ + 1, Nat.succ_pos _, fun n ι _ hι W h0 h1 α _ hα f => ?_⟩
  obtain ⟨β, i1, i2, g, hg1, hg2, hg3⟩ := fk_induction W h0 h1 hγ ⌈m / γ ^ 2⌉₊ α f (by
    have h2 : (Fintype.card ι : ℝ) ≤ m := by exact_mod_cast hι
    have h3 : (m : ℝ) ≤ ⌈m / γ ^ 2⌉₊ * γ ^ 2 := (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _)
    have h4 : 0 ≤ fkE W f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h5 := mul_le_mul_of_nonneg_right (h2.trans h3) (sq_nonneg (n : ℝ))
    linarith)
  have h2 : Fintype.card β ≤ Fintype.card (Fin (M₀ * 4 ^ ⌈m / γ ^ 2⌉₊ + 1)) := by
    rw [Fintype.card_fin]
    exact (hg1.trans (Nat.mul_le_mul_right _ hα)).trans (Nat.le_succ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h2
  refine ⟨fun x => e (g x), fun x x' hx => hg2 x x' (e.injective hx), fun a X Y => ?_⟩
  refine le_trans (le_of_eq ?_) (hg3 a X Y)
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← fkA_eq_avgK, fkA, fkA]
  simp only [Prod.mk.injEq, e.injective.eq_iff]

end TriangleGame
