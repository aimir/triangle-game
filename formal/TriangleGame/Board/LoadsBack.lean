module

public import TriangleGame.Board.Play
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Loads: the argument backwards in time

The main step in the proof of Lemma 11 (`B:load`) of the text, for plain numbers: `A s` are the loads at the end of
turn `s - 1` (without the pairs of step (6)), `b s` the loads at the start of step (6) of turn `s`, and `B s` are the
vertices served in turn `s`.
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- If one load is larger than `2 l` at the end of turn `t`, then, going back in time, there are more and more large
loads, although there are none at the start (appendix `B:apploads`, "Proof of `|P_t(x)| ≤ 2ℓ`"). -/
theorem loads_back {n l t : ℕ} {Γ D : ℝ} (A b : ℕ → Fin n → ℕ) (B : ℕ → Finset (Fin n))
    (hl : 0 < l) (hΓ : 0 < Γ) (hD : 0 ≤ D) (hD1 : D ≤ Γ / 4) (hD2 : 2 * l + D ≤ Γ / 2)
    (hH : ∀ i ≤ t + 1, 8 * D / Γ * (harmonic i : ℝ) ≤ 1)
    (hB : ∀ s ≤ t, ServeOk n (b s) l Γ (B s))
    (h0 : ∀ y, A 0 y = 0)
    (hA : ∀ s ≤ t, ∀ y, A (s + 1) y = if y ∈ B s then 0 else b s y)
    (hd : ∀ s ≤ t, ∃ d : Fin n → ℝ, (∀ y, 0 ≤ d y) ∧ (∀ y, (b s y : ℝ) ≤ A s y + d y) ∧ ∑ y, d y ≤ D)
    (hle : ∀ s ≤ t, ∀ y, A s y ≤ 2 * l) (x : Fin n) : A (t + 1) x ≤ 2 * l := by
  by_contra hcon
  push Not at hcon
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have key : ∀ i s, s + i = t + 1 → ∃ X : Finset (Fin n), X.Nonempty ∧
      (2 * l - 8 * D / Γ * (harmonic i : ℝ) * l) * X.card ≤ ∑ y ∈ X, (A s y : ℝ) ∧
      i * Γ / 4 ≤ ∑ y ∈ X, (A s y : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro s hs
      obtain rfl : s = t + 1 := by omega
      refine ⟨{x}, singleton_nonempty x, ?_, ?_⟩
      · have : (2 * l : ℝ) < A (t + 1) x := by exact_mod_cast hcon
        simp; linarith
      · simp
    | succ i ih =>
      intro s hs
      obtain ⟨X, hX, h1, h2⟩ := ih (s + 1) (by omega)
      have hst : s ≤ t := by omega
      have hi : i ≤ t + 1 := by omega
      set α : ℝ := 2 * l - 8 * D / Γ * (harmonic i : ℝ) * l with hα
      have hαl : (l : ℝ) ≤ α := by
        have := mul_le_mul_of_nonneg_right (hH i hi) hl'.le
        rw [hα]; linarith
      obtain ⟨hge, -, hord, hstop⟩ := hB s hst
      -- a vertex with a large load, which was not served
      obtain ⟨y, hy, hyα⟩ : ∃ y ∈ X, α ≤ (A (s + 1) y : ℝ) := by
        by_contra hno
        push Not at hno
        have := sum_lt_sum_of_nonempty hX hno
        rw [sum_const, nsmul_eq_mul] at this
        linarith [mul_comm α (X.card : ℝ)]
      have hyB : y ∉ B s := by
        intro hyB
        rw [hA s hst, ite_eq_left hyB, Nat.cast_zero] at hyα
        linarith
      rw [hA s hst, ite_eq_right hyB] at hyα
      have hly : l ≤ b s y := by
        have : (l : ℝ) ≤ b s y := hαl.trans hyα
        exact_mod_cast this
      obtain ⟨d, hd0, hd1, hd2⟩ := hd s hst
      -- the bound `Γ` stopped the services
      have hserved : Γ / 2 ≤ ∑ z ∈ B s, (b s z : ℝ) := by
        obtain ⟨z, -, hz⟩ := hstop y hyB hly
        have h3 : (A s z : ℝ) ≤ 2 * l := by exact_mod_cast hle s hst z
        have h4 : d z ≤ ∑ y, d y := single_le_sum (fun y _ => hd0 y) (mem_univ z)
        linarith [hd1 z]
      have hservedα : α * (B s).card ≤ ∑ z ∈ B s, (b s z : ℝ) := by
        rw [mul_comm, ← nsmul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun z hz => hyα.trans ?_
        exact_mod_cast hord z hz y hyB
      have hXs : ∑ z ∈ X, (A (s + 1) z : ℝ) = ∑ z ∈ X \ B s, (b s z : ℝ) := by
        rw [← sum_subset (sdiff_subset : X \ B s ⊆ X)]
        · refine sum_congr rfl fun z hz => ?_
          rw [hA s hst, ite_eq_right (mem_sdiff.1 hz).2]
        · intro z hz hz'
          have : z ∈ B s := by
            by_contra h
            exact hz' (mem_sdiff.2 ⟨hz, h⟩)
          rw [hA s hst, ite_eq_left this, Nat.cast_zero]
      have hU : ∑ z ∈ X ∪ B s, (b s z : ℝ) = ∑ z ∈ X, (A (s + 1) z : ℝ) + ∑ z ∈ B s, (b s z : ℝ) := by
        rw [hXs, ← sum_union sdiff_disjoint, sdiff_union_self_eq_union]
      have hback : ∑ z ∈ X ∪ B s, (b s z : ℝ) - D ≤ ∑ z ∈ X ∪ B s, (A s z : ℝ) := by
        have h3 : ∑ z ∈ X ∪ B s, (b s z : ℝ) ≤ ∑ z ∈ X ∪ B s, ((A s z : ℝ) + d z) :=
          sum_le_sum fun z _ => hd1 z
        have h4 : ∑ z ∈ X ∪ B s, d z ≤ ∑ z, d z :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hd0 z
        rw [sum_add_distrib] at h3
        linarith
      have hM : ((i + 1 : ℕ) : ℝ) * Γ / 4 ≤ ∑ z ∈ X ∪ B s, (A s z : ℝ) := by
        push_cast
        linarith
      refine ⟨X ∪ B s, hX.mono subset_union_left, ?_, hM⟩
      have hi1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
      -- the number of the vertices
      have hcard : ((i + 1 : ℕ) : ℝ) * Γ ≤ 8 * l * (X ∪ B s).card := by
        have : ∑ z ∈ X ∪ B s, (A s z : ℝ) ≤ (X ∪ B s).card • (2 * l : ℝ) :=
          sum_le_card_nsmul _ _ _ fun z _ => by exact_mod_cast hle s hst z
        rw [nsmul_eq_mul] at this
        linarith
      have hloss : D ≤ 8 * D / Γ * ((i + 1 : ℕ) : ℝ)⁻¹ * l * (X ∪ B s).card := by
        have h5 : D * (((i + 1 : ℕ) : ℝ) * Γ) ≤ D * (8 * l * (X ∪ B s).card) :=
          mul_le_mul_of_nonneg_left hcard hD
        have h6 : 8 * D / Γ * ((i + 1 : ℕ) : ℝ)⁻¹ * l * (X ∪ B s).card
            = D * (8 * l * (X ∪ B s).card) / (((i + 1 : ℕ) : ℝ) * Γ) := by
          field_simp
        rw [h6, le_div_iff₀ (mul_pos hi1 hΓ)]
        exact h5
      have hcu : ((X ∪ B s).card : ℝ) ≤ X.card + (B s).card := by exact_mod_cast card_union_le X (B s)
      have h7 : α * (X ∪ B s).card ≤ α * X.card + α * (B s).card := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hcu (hl'.le.trans hαl)
      rw [harmonic_succ]
      push_cast at hloss ⊢
      have h8 : (2 * (l : ℝ) - 8 * D / Γ * ((harmonic i : ℝ) + ((i : ℝ) + 1)⁻¹) * l) * (X ∪ B s).card
          = α * (X ∪ B s).card - 8 * D / Γ * ((i : ℝ) + 1)⁻¹ * l * (X ∪ B s).card := by
        rw [hα]; ring
      rw [h8]
      linarith
  obtain ⟨X, hX, h1, h2⟩ := key (t + 1) 0 (by omega)
  have h3 : ∑ y ∈ X, (A 0 y : ℝ) = 0 := sum_eq_zero fun y _ => by simp [h0]
  rw [h3] at h2
  have : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) * Γ / 4 := by positivity
  linarith

end TriangleGame
