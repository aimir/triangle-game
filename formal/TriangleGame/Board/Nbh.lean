module

public import TriangleGame.Board.NbhRep
public import TriangleGame.Board.Bulk

/-!
# Lemma 13 (with weights) and Lemma 14 of the text
-/

@[expose] public section

namespace TriangleGame

/-- Lemma 1 (`l:rep`) of `part2/finite.tex`: for almost all vertices `k` Maker's neighbours of `k` are distributed,
in all sets given by times and weights, as `D̃(k, ·)` says. -/
theorem nbhOk (K : Cst) : ∃ fam : ∀ n, TestFam n, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ),
    Basic K P T → (fam n).Cal K P T → NbhOk K ε P T := by
  refine ⟨nbhRepFam, fun ε hε => ?_⟩
  obtain ⟨N₀, h⟩ := nbhOk_fam K ε hε
  exact ⟨N₀, fun n hn P T hB => h n hn P T hB.toBasic0⟩

/-- Lemma 14 (`B:bulk`) of the text: the balances of the free claims and of the threats, summed over any set of
vertices, are small. -/
theorem bulkOk (K : Cst) (R : ℕ) (hR : 0 < R) : ∃ fam : ∀ n, TestFam n, ∀ ε > 0, ∃ ε' > 0, ∃ N₀, ∀ n ≥ N₀,
    ∀ (P : Course (Pr n)) (T : ℕ), Basic K P T → NbhOk K ε' P T → (fam n).Cal K P T → BulkOk K R ε P T :=
  ⟨bulkFam K R, bulkOk_fam K R⟩

end TriangleGame
