module

public import TriangleGame.GroupModel.PairRule

/-!
# The proof for `Challenge.lean`

The theorem has the same name and the same statement as in `Challenge.lean`. The definitions come from
`TriangleGame/GroupModel/Defs.lean`, and the proof is the theorem `pairRule` of the library.
-/

@[expose] public section

namespace TriangleGame.GroupModel

theorem pairRule_margin (β : ℝ) (hβ : 2 < β) (ι : Type) [Fintype ι] [DecidableEq ι] (m : ι → ℝ)
    (T : ℝ) (plan : ℝ → ι × ι) (D H : ℝ → ι → ι → ℝ) (hm : ∀ k, 0 < m k) (hsum : ∑ k, m k = 1)
    (h : IsPlay β m T plan D H) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (a b : ι) :
    eta (edge (level m (D t) a) (level m (D t) b)) ≤ 1 - S m (D t) (H t) a b ∧
      eta (√(1 - 2 / β)) ≤ eta (edge (level m (D t) a) (level m (D t) b)) ∧
      0 < eta (√(1 - 2 / β)) :=
  pairRule β hβ ι m T plan D H hm hsum h t ht a b

end TriangleGame.GroupModel
