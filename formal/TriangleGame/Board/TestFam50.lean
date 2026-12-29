module

public import TriangleGame.Board.Core

/-!
# The union of families of tests

The parts have weights with the sum at most `1`. A union of up to fifty parts has the sum at most `50`, and with the
factor `1/100` (and both signs of every test) this is what the calibration theorem allows.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-- Like `TestFam`, but the sum of the weights is at most `50`. -/
structure TestFam50 (n : ℕ) where
  ι : Type
  [fin : Fintype ι]
  F : ι → Test (Pr n)
  w : ι → ℝ
  w_pos : ∀ i, 0 < w i
  w_sum : ∑ i, w i ≤ 50
  bdd : ∀ i P t e, |F i P t e| ≤ 1
  adapted : ∀ i, Adapted (F i)

attribute [instance] TestFam50.fin

def TestFam50.Cal (K : Cst) (f : TestFam50 n) (P : Course (Pr n)) (T : ℕ) : Prop :=
  ∀ i, ∀ t ≤ T, Calib (jn n) n (K.q n) K.C₀ (f.w i / 100) (Erdos778.boardEdges n) P (f.F i) t

/-- The union of at most fifty families. -/
def TestFam50.union {k : ℕ} (hk : k ≤ 50) (f : Fin k → TestFam n) : TestFam50 n where
  ι := Σ a, (f a).ι
  F i := (f i.1).F i.2
  w i := (f i.1).w i.2
  w_pos i := (f i.1).w_pos i.2
  w_sum := by
    rw [Fintype.sum_sigma]
    calc ∑ a, ∑ i, (f a).w i ≤ ∑ _a : Fin k, (1 : ℝ) := sum_le_sum fun a _ => (f a).w_sum
      _ ≤ 50 := by simpa using (by exact_mod_cast hk : (k : ℝ) ≤ 50)
  bdd i := (f i.1).bdd i.2
  adapted i := (f i.1).adapted i.2

theorem TestFam50.cal_union (K : Cst) {k : ℕ} (hk : k ≤ 50) (f : Fin k → TestFam n) (P : Course (Pr n)) (T : ℕ)
    (h : (TestFam50.union hk f).Cal K P T) (a : Fin k) : (f a).Cal K P T :=
  fun i t ht => h ⟨a, i⟩ t ht

end TriangleGame
