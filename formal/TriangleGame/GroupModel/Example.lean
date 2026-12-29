module

public import TriangleGame.GroupModel.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith

/-!
# A play that can be written down

A test of the definitions: with a single group, Maker can only play the pair `(a, a)`. Then `D = t`,
`S = 2 t H` and the two kinds of claims add up to `H' = -β`, so `H = 1 - β t`. This play goes on until
everything is closed at the time `1 / β`. The file is not used in the proof of the theorem.
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set

theorem isPlay_one_group {β T : ℝ} (hβ : 1 / 2 ≤ β) (hT : T ≤ 1 / β) :
    IsPlay β (fun _ : Fin 1 ↦ 1) T (fun _ ↦ (0, 0)) (fun t _ _ ↦ t) (fun t _ _ ↦ 1 - β * t) where
  D_zero _ _ := rfl
  H_zero _ _ := by simp
  D_cont _ _ := continuousOn_id
  H_cont _ _ := by fun_prop
  rules := by
    have hβ0 : 0 < β := by linarith
    refine ⟨∅, finite_empty, fun t ht _ ↦ ⟨Filter.Eventually.of_forall fun _ ↦ rfl, ?_, ?_, ?_⟩⟩
    · have : t * β < 1 := (lt_div_iff₀ hβ0).1 (ht.2.trans_le hT)
      linarith
    · intro k l
      rw [Subsingleton.elim k 0, Subsingleton.elim l 0]
      simpa [speed] using hasDerivAt_id' t
    · intro k l
      rw [Subsingleton.elim k 0, Subsingleton.elim l 0]
      have h1 : HasDerivAt (fun s ↦ 1 - β * s) (-β) t := by
        simpa using ((hasDerivAt_id' t).const_mul β).const_sub 1
      refine h1.congr_deriv ?_
      have h2 : (0:ℝ) ≤ 1 - (t * (1 - β * t) + t * (1 - β * t)) := by
        nlinarith [sq_nonneg (2 * β * t - 1), sq_nonneg (t - 1), ht.1]
      simp only [sqSpeed, S, speed, Finset.univ_unique, Finset.sum_singleton, one_mul,
        Subsingleton.elim (default : Fin 1) 0, and_self, or_self, ite_true]
      rw [max_eq_left h2]
      ring

end TriangleGame.GroupModel
