module

public import TriangleGame.Board.Calibration

/-!
# Calibration of families without signs, and of several families at once

Corollaries of the calibration theorem in the form in which the tests of the text are used.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {E : Type*} [DecidableEq E]

/-- `V_F` is at most the sum of any bounds for the movements in the single turns. -/
theorem Vsum_le (B : Finset E) (P : Course E) (F : Test E) (t : ℕ) (v : ℕ → ℝ) (hv : ∀ s < t, 0 ≤ v s)
    (h : ∀ s < t, ∀ e ∈ opn B P (s + 1), |F P (s + 1) e - F P s e| ≤ v s) :
    Vsum B P F t ≤ ∑ s ∈ range t, v s :=
  sum_le_sum fun s hs => Calibration.mov_le B P F s (hv s (mem_range.1 hs)) (h s (mem_range.1 hs))

/-- Theorem 9 (`B:cal`) for a family that need not contain `-F` with `F`: the weights are halved. -/
theorem calibration' {ι : Type*} [Fintype ι] (B : Finset E) (F : ι → Test E) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i ≤ 1)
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
        ∀ i, ∀ t ≤ T, Calib j n q C₀ (w i / 2) B P (F i) t := by
  obtain ⟨rule, h1, h2, h3, h4⟩ := calibration B
    (fun x : ι × Bool => if x.2 then F x.1 else fun P t e => -F x.1 P t e) (fun x => w x.1 / 2)
    (fun x => half_pos (hw x.1))
    (by
      rw [Fintype.sum_prod_type]
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hw1
      simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
      push_cast; ring)
    (fun x => (x.1, !x.2))
    (by rintro ⟨i, b⟩; cases b <;> simp)
    (fun _ => rfl) (by simp)
    (by rintro ⟨i, b⟩ P t e; cases b <;> simpa using hF i P t e)
    (by
      rintro ⟨i, b⟩ P P' t h
      have := hA i P P' t h
      cases b <;> simp [this])
    j n q hj hn hq C₀ hC
  refine ⟨rule, h1, h2, h3, fun P T hL ho hf hr i t ht => ?_⟩
  simpa using h4 P T hL ho hf hr (i, true) t ht

/-- Theorem 9 (`B:cal`) for finitely many finite families at once. In each family all tests have the same weight,
and all families have the same total weight. The error term is written out in `errF_union`. -/
theorem calibration_union {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (B : Finset E) (F : ∀ k, ι k → Test E)
    (hF : ∀ k i P t e, |F k i P t e| ≤ 1) (hA : ∀ k i, Adapted (F k i))
    (j n q : ℕ) (hj : 40 ≤ j) (hn : 0 < n) (hq : 0 < q) (C₀ : ℝ) (hC : 0 < C₀) :
    ∃ rule : Course E → ℕ → Finset E → ℕ → Finset E,
      (∀ O f, Adapted fun P t => rule P t O f) ∧
      (∀ P t O f, rule P t O f ⊆ O) ∧
      (∀ P t O f, f ≤ O.card → (rule P t O f).card = f) ∧
      ∀ P T, Legal B P T → (opn B P T).Nonempty →
        (∀ t < T, 0 < (P t).free.card ∧ (P t).free.card ≤ q ∧ gw n q P t ≤ C₀) →
        (∀ t < T, ∃ O, opn B P (t + 1) ⊆ O ∧ O ⊆ (opn B P t).erase (P t).m ∧
          (P t).free = rule P t O (P t).free.card) →
        ∀ k i, ∀ t ≤ T,
          Calib j n q C₀ (1 / (Fintype.card κ * Fintype.card (ι k)) / 2) B P (F k i) t := by
  have hι : ∀ k, (0 : ℝ) < Fintype.card (ι k) := fun k => by exact_mod_cast Fintype.card_pos
  obtain ⟨rule, h1, h2, h3, h4⟩ := calibration' B (fun x : Σ k, ι k => F x.1 x.2)
    (fun x => 1 / (Fintype.card κ * Fintype.card (ι x.1)))
    (fun x => by
      have : Nonempty κ := ⟨x.1⟩
      have hκ : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
      have := hι x.1
      positivity)
    (by
      rw [Fintype.sum_sigma]
      have e : ∀ k, ∑ _i : ι k, 1 / ((Fintype.card κ : ℝ) * Fintype.card (ι k)) = 1 / Fintype.card κ := by
        intro k
        have : Nonempty κ := ⟨k⟩
        have hκ : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have := (hι k).ne'
        rw [sum_const, nsmul_eq_mul, card_univ]
        field_simp
      simp only [e]
      rw [sum_const, nsmul_eq_mul, card_univ, mul_one_div]
      exact div_self_le_one _)
    (fun x => hF x.1 x.2) (fun x => hA x.1 x.2) j n q hj hn hq C₀ hC
  exact ⟨rule, h1, h2, h3, fun P T hL ho hf hr k i t ht => h4 P T hL ho hf hr ⟨k, i⟩ t ht⟩

/-- The error term for the weights of `calibration_union`, where `a` is the number of the families and `b` the
number of the tests of the family. -/
theorem errF_union (j q a b : ℕ) (B : Finset E) (P : Course E) (F : Test E) (t : ℕ) :
    errF j q (1 / ((a : ℝ) * b) / 2) B P F t
      = (j : ℝ) ^ 2 * q * Real.log (4 * a * b) + 24 / j * Asum P F t + 2 * j * q * Vsum B P F t := by
  have : 2 / (1 / ((a : ℝ) * b) / 2) = 4 * a * b := by
    rw [div_div_eq_mul_div, div_div_eq_mul_div, div_one]; ring
  unfold errF
  rw [this]

end TriangleGame
