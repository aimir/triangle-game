import TriangleGame.Play.Final
import TriangleGame.Row.Main
import TriangleGame.Board.End

/-!
# The result: `q*(n) = (√2 + o(1)) √n`
-/

namespace TriangleGame

/-- Breaker wins with `(√2 + ε) √n` edges per turn, for large `n`. -/
theorem upperBound : UpperBound := upperBound_of_rowTheorem Row.rowTheorem

/-- Theorem `T` of the text. -/
theorem thresholdTheorem : ThresholdTheorem := threshold_of_upperBound upperBound

end TriangleGame
