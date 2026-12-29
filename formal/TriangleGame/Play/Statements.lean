module

public import TriangleGame.Game
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# The statement about the game
-/

@[expose] public section

open Erdos778 Filter Topology

namespace TriangleGame

/-- `q*(n)`: the least number of edges per turn with which Breaker wins the triangle game on `K_n`. -/
noncomputable def qStar (n : ℕ) : ℕ := sInf {q | ¬ MakerWins n q}

/-- The upper bound: Breaker wins with `(√2 + ε) √n` edges per turn if `n` is large. -/
def UpperBound : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, (√2 + ε) * √n ≤ q → ¬ MakerWins n q

/-- The lower bound of Chvátal and Erdős. -/
def LowerBound : Prop :=
  ∀ n q : ℕ, 4 ≤ n → (q : ℝ) < √(2 * n - 2) - 3 / 2 → MakerWins n q

/-- The result: `q*(n) = (√2 + o(1)) √n`. -/
def ThresholdTheorem : Prop :=
  Tendsto (fun n : ℕ => (qStar n : ℝ) / √n) atTop (𝓝 √2)

end TriangleGame
