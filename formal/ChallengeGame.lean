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
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/-!
# The statement that is checked: the threshold of the triangle game

This file contains all that a reader has to trust about the meaning of the result: the definition of the game and the
statement of the theorem, without the proof (`sorry`). It imports only Mathlib and nothing from the library
`TriangleGame`. `SolutionGame.lean` contains the same statement with the proof, and
`scripts/verify-comparator.sh comparator-game.json` compares the two and lets several independent kernels check the proof.

The definitions in the namespace `Erdos778` are copied verbatim from `FormalConjectures/ErdosProblems/778.lean` in
`google-deepmind/formal-conjectures` (commit `eaef1164e46409d504791834b49da8428f8b0db0`). They are the encoding of
biased games that is used there for Erdős Problem 778.
-/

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

/-- **The threshold of the triangle game is `√2 √n`.** Maker claims one edge of `K_n` per turn and moves first, Breaker
claims `q` edges per turn, and Maker wants a triangle.

1. For every `ε > 0` and all large `n` Breaker wins if `q ≥ (√2 + ε) √n`.
2. Maker wins if `n ≥ 4` and `q < √(2n - 2) - 3/2`.
3. So the least `q` with which Breaker wins, divided by `√n`, tends to `√2`. -/
theorem triangle_game_threshold :
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, (√2 + ε) * √n ≤ q → ¬ MakerWins n q) ∧
    (∀ n q : ℕ, 4 ≤ n → (q : ℝ) < √(2 * n - 2) - 3 / 2 → MakerWins n q) ∧
    Tendsto (fun n : ℕ => (qStar n : ℝ) / √n) atTop (𝓝 √2) := by
  sorry

end TriangleGame
