/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# The statement that is checked: `q*(n) - √(2n)` tends to infinity

All that a reader has to trust: the definition of the game and the theorem, without its proof (`sorry`). `SolutionGap.lean` has the
same statement with the proof, and `scripts/verify-comparator.sh comparator-gap.json` compares the two.
The namespace `Erdos778` is copied verbatim from `FormalConjectures/ErdosProblems/778.lean` in
`google-deepmind/formal-conjectures` (commit `eaef1164e46409d504791834b49da8428f8b0db0`).
-/

@[expose] public section

namespace Erdos778

/-- The edges of the complete graph $K_n$ on `Fin n`. -/
abbrev boardEdges (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset

/--
`FirstWins n p q win fuel firstToMove red blue` says that the first player can force
`win red' blue'`, where `red'` and `blue'` are the final edge sets of the first and the second
player, starting from the position in which they have claimed `red` and `blue`.

On a turn of the first player (`firstToMove = true`) the first player chooses `min p k` of the
`k` unclaimed edges; on a turn of the second player they choose `min q k` of them. The first
player needs one choice that works, and must win against every choice of the second player.
The game ends when every edge is claimed. Starting with `fuel` equal to the number of edges is
enough when `1 ≤ p` and `1 ≤ q`, because every move then claims at least one edge.

The second player wins exactly when `FirstWins` fails: the game is finite, so the second player
then has a strategy that forces `¬ win red' blue'`.
-/
def FirstWins (n p q : ℕ) (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) :
    ℕ → Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop
  | 0, _, red, blue => win red blue
  | fuel + 1, firstToMove, red, blue =>
    let free := boardEdges n \ (red ∪ blue)
    if free = ∅ then win red blue
    else if firstToMove then
      ∃ S ⊆ free, S.card = min p free.card ∧ FirstWins n p q win fuel false (red ∪ S) blue
    else
      ∀ S ⊆ free, S.card = min q free.card → FirstWins n p q win fuel true red (blue ∪ S)

/-- The first player wins the biased game on $K_n$ with `p` edges per first-player turn, `q`
edges per second-player turn, and winning condition `win` for the first player. -/
def BiasedFirstWins (n p q : ℕ)
    (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) : Prop :=
  FirstWins n p q win (boardEdges n).card true ∅ ∅

/-- The graph on `Fin n` with edge set `s`. -/
abbrev graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

end Erdos778

namespace TriangleGame

open Erdos778 Filter Topology

/-- Maker wins the triangle game on `K_n` in which he claims one edge per turn, moves first, and
Breaker claims `q` edges per turn: he can force a triangle in his own graph. -/
def MakerWins (n q : ℕ) : Prop :=
  BiasedFirstWins n 1 q fun red _ ↦ ¬ (graphOf red).CliqueFree 3

/-- `q*(n)`: the least number of edges per turn with which Breaker wins the triangle game on `K_n`. -/
noncomputable def qStar (n : ℕ) : ℕ := sInf {q | ¬ MakerWins n q}

/-- **No bounded error term is possible in the triangle game.** Maker claims one edge of `K_n` per turn and moves first, Breaker
claims `q` edges per turn, and Maker wants a triangle.

1. For every real number `A` and all large `n` Maker wins if `q ≤ √(2n) + A`.
2. So `q*(n) - √(2n)` tends to infinity. -/
theorem triangle_game_gap :
    (∀ A : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, (q : ℝ) ≤ √(2 * n) + A → MakerWins n q) ∧
    Tendsto (fun n : ℕ => (qStar n : ℝ) - √(2 * n)) atTop atTop := by
  sorry

end TriangleGame
