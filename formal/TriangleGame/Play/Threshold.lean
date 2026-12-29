module

public import TriangleGame.Play.Final
public import TriangleGame.Row.Main
public import TriangleGame.Board.End

/-!
# The result: `q*(n) = (√2 + o(1)) √n`
-/

@[expose] public section

namespace TriangleGame

/-- Breaker wins with `(√2 + ε) √n` edges per turn, for large `n`. -/
theorem upperBound : UpperBound := upperBound_of_rowTheorem Row.rowTheorem

/-- Theorem `T` of the text. -/
theorem thresholdTheorem : ThresholdTheorem := threshold_of_upperBound upperBound

end TriangleGame
