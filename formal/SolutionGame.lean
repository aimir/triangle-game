module

public import TriangleGame.Play.Threshold

/-!
# The proof for `ChallengeGame.lean`

The theorem has the same name and the same statement as in `ChallengeGame.lean`. The definitions come from
`TriangleGame/Game.lean` and `TriangleGame/Play/Statements.lean`.
-/

@[expose] public section

namespace TriangleGame

open Erdos778 Filter Topology

/-- **The threshold of the triangle game is `√2 √n`.** Maker claims one edge of `K_n` per turn and moves first, Breaker
claims `q` edges per turn, and Maker wants a triangle.

1. For every `ε > 0` and all large `n` Breaker wins if `q ≥ (√2 + ε) √n`.
2. Maker wins if `n ≥ 4` and `q < √(2n - 2) - 3/2`.
3. So the least `q` with which Breaker wins, divided by `√n`, tends to `√2`. -/
theorem triangle_game_threshold :
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, (√2 + ε) * √n ≤ q → ¬ MakerWins n q) ∧
    (∀ n q : ℕ, 4 ≤ n → (q : ℝ) < √(2 * n - 2) - 3 / 2 → MakerWins n q) ∧
    Tendsto (fun n : ℕ => (qStar n : ℝ) / √n) atTop (𝓝 √2) :=
  ⟨upperBound, lowerBound, thresholdTheorem⟩

end TriangleGame
