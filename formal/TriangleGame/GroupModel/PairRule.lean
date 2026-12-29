import TriangleGame.GroupModel.AxisMain
import TriangleGame.GroupModel.Main

/-!
# Part I: the pair rule in the group model

The final theorem. Near the axes it uses `Core.axis`, elsewhere the certificate `Cert.sq_all`; both
are put together in `Main.lean`.
-/

namespace TriangleGame.GroupModel

/-- Theorem "main" of Part I of `paper/sqrt2_long.tex`: for `β > 2` the pair rule keeps
`1 - S_{ab} ≥ η (e_{ab}) ≥ η (√(1 - 2 / β)) > 0` for all pairs at all times. -/
theorem pairRule : PairRuleTheorem :=
  pairRule_of_axis fun _ _ _ _ _ _ _ _ h hH _ _ hab he ↦ h.axis hH hab he

end TriangleGame.GroupModel
