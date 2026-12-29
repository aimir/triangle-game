module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The statement that is checked: the pair rule in the group model

This file contains all that a reader has to trust about the meaning of the result: the definitions
of the model and the statement of the theorem, without the proof (`sorry`). It imports only Mathlib
and nothing from the library `TriangleGame`.

`Solution.lean` contains the same statement with the proof. `scripts/verify-comparator.sh` tests that
the two statements and all definitions in them are the same, that the proof uses only the three
standard axioms of Lean, and that several independent kernels accept it.

The definitions are copies of those in `TriangleGame/GroupModel/Defs.lean`, with the same names. If a
definition is changed in one of the two files only, the comparison fails.

## The model

There are finitely many groups `k : ι` with masses `m k > 0`, `∑ m k = 1`. The state is given by two
symmetric matrices `D` (density of Maker's edges) and `H` (share of the pairs that are still open).
While Maker plays the pair `ab`, `D a b` grows at unit speed, every `H k l` gets the factor
`exp (-β d(D²) k l)` (forced claims), and in addition `H a b` falls at the rate `β (1 - S a b)⁺`
(free claims, the pair rule).
-/

@[expose] public section

namespace TriangleGame.GroupModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `x_a = ∑ m_k D_{ak}`, the level of the group `a`. -/
def level (m : ι → ℝ) (D : ι → ι → ℝ) (a : ι) : ℝ := ∑ k, m k * D a k

/-- `S_{ab} = ∑ m_k (D_{ak} H_{bk} + D_{bk} H_{ak})`, the scaled number of threats at the pair `ab`. -/
def S (m : ι → ℝ) (D H : ι → ι → ℝ) (a b : ι) : ℝ :=
  ∑ k, m k * (D a k * H b k + D b k * H a k)

/-- The speed of `D k l` while Maker plays the pair `p`: it is `1` for the entries `(p.1, p.2)` and
`(p.2, p.1)`, and `0` for all others. -/
def speed (p : ι × ι) (k l : ι) : ℝ :=
  if (k = p.1 ∧ l = p.2) ∨ (k = p.2 ∧ l = p.1) then 1 else 0

/-- The time derivative of `(D²)_{kl} = ∑ m_j D_{kj} D_{lj}` while Maker plays the pair `p`. -/
def sqSpeed (m : ι → ℝ) (D : ι → ι → ℝ) (p : ι × ι) (k l : ι) : ℝ :=
  ∑ j, m j * (speed p k j * D l j + D k j * speed p l j)

/-- `IsPlay β m T plan D H`: on the time interval `[0, T]` the matrices `D t`, `H t` are the course of
the group model with parameter `β` and masses `m`, when Maker plays the pair `plan t` at time `t`.

Maker changes his pair only finitely often: outside a finite set `B` of times `plan` is locally
constant. He may only play a pair `ab` with `H a b > 0`; `a = b` is allowed. -/
structure IsPlay (β : ℝ) (m : ι → ℝ) (T : ℝ) (plan : ℝ → ι × ι) (D H : ℝ → ι → ι → ℝ) : Prop where
  /-- At the start nothing is played. -/
  D_zero : ∀ k l, D 0 k l = 0
  /-- At the start everything is open. -/
  H_zero : ∀ k l, H 0 k l = 1
  D_cont : ∀ k l, ContinuousOn (fun t ↦ D t k l) (Set.Icc 0 T)
  H_cont : ∀ k l, ContinuousOn (fun t ↦ H t k l) (Set.Icc 0 T)
  /-- The rules of the game, valid at all but finitely many times. -/
  rules : ∃ B : Set ℝ, B.Finite ∧ ∀ t ∈ Set.Ioo 0 T, t ∉ B →
    (∀ᶠ s in nhds t, plan s = plan t) ∧
    0 < H t (plan t).1 (plan t).2 ∧
    (∀ k l, HasDerivAt (fun s ↦ D s k l) (speed (plan t) k l) t) ∧
    (∀ k l, HasDerivAt (fun s ↦ H s k l)
      (-β * sqSpeed m (D t) (plan t) k l * H t k l
        - speed (plan t) k l * (β * max (1 - S m (D t) (H t) k l) 0)) t)

/-- The piecewise linear function `η` of the paper, with `η 0 = 0`, `η .01 = .0036`, `η .05 = .0235`,
`η .1 = .05`, `η .15 = .07`, and `η e = .085` for `e ≥ .2`. -/
noncomputable def eta (e : ℝ) : ℝ :=
  if e ≤ 0.01 then 0.36 * e
  else if e ≤ 0.05 then 0.0036 + 0.4975 * (e - 0.01)
  else if e ≤ 0.1 then 0.0235 + 0.53 * (e - 0.05)
  else if e ≤ 0.15 then 0.05 + 0.4 * (e - 0.1)
  else if e ≤ 0.2 then 0.07 + 0.3 * (e - 0.15)
  else 0.085

/-- `e_{ab} = max (min (x_a, x_b), 1 - max (x_a, x_b))` as a function of the two levels. -/
noncomputable def edge (x y : ℝ) : ℝ := max (min x y) (1 - max x y)

/-- **The pair rule keeps a margin.** For `β > 2`, for all masses, all plans of Maker, all times `t`
and all pairs `a`, `b` (`a = b` is allowed), `1 - S a b ≥ η (e a b) ≥ η (√(1 - 2 / β)) > 0`. So every
pair stays below `S = 1` by a margin that depends only on `β`: not on the number of groups, nor their
masses, nor Maker's plan. -/
theorem pairRule_margin (β : ℝ) (hβ : 2 < β) (ι : Type) [Fintype ι] [DecidableEq ι] (m : ι → ℝ)
    (T : ℝ) (plan : ℝ → ι × ι) (D H : ℝ → ι → ι → ℝ) (hm : ∀ k, 0 < m k) (hsum : ∑ k, m k = 1)
    (h : IsPlay β m T plan D H) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (a b : ι) :
    eta (edge (level m (D t) a) (level m (D t) b)) ≤ 1 - S m (D t) (H t) a b ∧
      eta (√(1 - 2 / β)) ≤ eta (edge (level m (D t) a) (level m (D t) b)) ∧
      0 < eta (√(1 - 2 / β)) := by
  sorry

end TriangleGame.GroupModel
