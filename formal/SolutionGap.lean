module

public import TriangleGame.Lead.Main

/-!
# The proof for `ChallengeGap.lean`

The theorem has the same name and the same statement as in `ChallengeGap.lean`. The definitions come from
`TriangleGame/Game.lean` and `TriangleGame/Play/Statements.lean`.
-/

@[expose] public section

namespace TriangleGame

open Erdos778 Filter Topology

/-- **No bounded error term is possible in the triangle game.** Maker claims one edge of `K_n` per turn and moves first, Breaker
claims `q` edges per turn, and Maker wants a triangle.

1. For every real number `A` and all large `n` Maker wins if `q ≤ √(2n) + A`.
2. So `q*(n) - √(2n)` tends to infinity. -/
theorem triangle_game_gap :
    (∀ A : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, (q : ℝ) ≤ √(2 * n) + A → MakerWins n q) ∧
    Tendsto (fun n : ℕ => (qStar n : ℝ) - √(2 * n)) atTop atTop :=
  ⟨maker_beyond_sqrt, qStar_sub_sqrt_tendsto⟩

end TriangleGame
