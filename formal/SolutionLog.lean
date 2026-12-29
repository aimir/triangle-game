module

public import TriangleGame.Lead.LogBound

/-!
# The proof for `ChallengeLog.lean`

The theorem has the same name and the same statement as in `ChallengeLog.lean`. The definitions come from
`TriangleGame/Game.lean` and `TriangleGame/Play/Statements.lean`.
-/

@[expose] public section

namespace TriangleGame

open Erdos778

/-- **The error term in the triangle game is at least of order `ln n`.** Maker claims one edge of `K_n` per turn and moves first, Breaker
claims `q` edges per turn, and Maker wants a triangle. `q*(n)` is the least `q` with which Breaker wins. There is a constant `C` such that
`q*(n) ≥ √(2n) + ln(n)/250 - C` for all `n ≥ 1`. -/
theorem triangle_game_log :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → √(2 * n) + Real.log n / 250 - C ≤ qStar n :=
  qStar_ge_sqrt_add_log

end TriangleGame
