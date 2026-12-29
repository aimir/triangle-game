module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The constants of Part II
-/

@[expose] public section

namespace TriangleGame

/-- The constants that do not depend on the number `n` of vertices. `hb` is the function `h̄`; about it we use only
the properties below. `δ` is the constant of Theorem 2 of the text. -/
structure Cst where
  β : ℝ
  ρ : ℝ
  δ : ℝ
  η : ℝ
  hb : ℝ → ℝ
  β_gt : 2 < β
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 2
  η_pos : 0 < η
  η_le : η ≤ 1 / 2
  hb_nonneg : ∀ x, 0 ≤ x → 0 ≤ hb x
  hb_le : ∀ x, 0 ≤ x → hb x ≤ 1 / 2
  hb_lip : ∀ x y, 0 ≤ x → 0 ≤ y → |hb x - hb y| ≤ |x - y|
  hb_ge : ∀ x, 1 / 4 ≤ x → η ≤ hb x

/-- The numbers of the finite version: cells per unit of the clock `R`, quality `γ` and number `M` of the classes,
bound `ξ` for the flags, length `ν` of a window. -/
structure Str where
  R : ℕ
  M : ℕ
  γ : ℝ
  ξ : ℝ
  ν : ℝ
  R_pos : 0 < R
  M_pos : 0 < M
  γ_pos : 0 < γ
  ξ_pos : 0 < ξ
  ν_pos : 0 < ν
  ν_le : ν ≤ 1

namespace Cst

variable (K : Cst)

noncomputable def C₀ : ℝ := 1 / (K.η * K.β)

noncomputable def Λ : ℝ := 2 * K.C₀

noncomputable def T₁ : ℝ := 3 * K.C₀ + 2

/-- `q = ⌈√(β n)⌉`. -/
noncomputable def q (n : ℕ) : ℕ := ⌈√(K.β * n)⌉₊

/-- `β_n = q² / n`. -/
noncomputable def βn (n : ℕ) : ℝ := (K.q n : ℝ) ^ 2 / n

/-- `Γ = ρ q ln³ n / 16`: the bound for the loads served in one turn. -/
noncomputable def Γ (n : ℕ) : ℝ := K.ρ * K.q n * Real.log n ^ 3 / 16

/-- `B = 2 β C₀²`, so that `exp (β_n Q) ≤ exp B`. -/
noncomputable def B : ℝ := 2 * K.β * K.C₀ ^ 2

end Cst

/-- `j = ⌈ln ln n⌉`. -/
noncomputable def jn (n : ℕ) : ℕ := ⌈Real.log (Real.log n)⌉₊

/-- `ℓ = ⌈n^{1/10}⌉`. -/
noncomputable def elln (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 10 : ℝ)⌉₊

/-- `Θ = ln⁵ n`. -/
noncomputable def Θn (n : ℕ) : ℝ := Real.log n ^ 5

namespace Str

variable (Z : Str)

/-- `θ = ν^{1/4}`. -/
noncomputable def θ : ℝ := Z.ν ^ (1 / 4 : ℝ)

/-- `σ = ν^{1/3}`. -/
noncomputable def σ : ℝ := Z.ν ^ (1 / 3 : ℝ)

/-- The checkpoint `s_w = ⌈w ν n q⌉`. -/
noncomputable def ck (K : Cst) (n w : ℕ) : ℕ := ⌈w * Z.ν * n * K.q n⌉₊

/-- The number of cells: `N = ⌈T₁ R⌉`. -/
noncomputable def N (K : Cst) : ℕ := ⌈K.T₁ * Z.R⌉₊

end Str

end TriangleGame
