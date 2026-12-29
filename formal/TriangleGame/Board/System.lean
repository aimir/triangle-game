module

public import TriangleGame.Row.Defs

/-!
# Approximate rows: the finite table of averages

This is Definition 8 (`d:sys`) and Proposition 10 (`p:rep`) of `part2/finite.tex`. The classes are the elements of a
finite type `κ`; the index `none` stands for the critical vertex `*`, and `some A` for the class `A`. The cells of
the clocks are the numbers `1, …, N`.
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- The inequality of Theorem 2 of the text for fixed `ζ` and `δ`. -/
def RowAt (h : ℝ → ℝ) (ζ δ : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (m : Ω → ℝ), (∀ ω, 0 < m ω) →
    ∑ ω, m ω = 1 → ∀ a b : Row Ω, a.IsRow h m → b.IsRow h m → Row.Closes m a b → Row.Closes m b a →
    ζ ^ 2 ≤ mean m (a.H a.x) → ζ ^ 2 ≤ mean m (b.H b.x) →
    max (h a.x) (h b.x) + δ ≤ 1 - Row.S m a b

/-- The numbers of Definition 8: `D a K i j`, `H a K i`, `τ a i`, and the errors `e a K`, `e' a i K` with their
bounds `ê a`. -/
structure Sys (κ : Type) where
  N : ℕ
  R : ℝ
  m : κ → ℝ
  D : Option κ → κ → ℕ → ℕ → ℝ
  H : Option κ → κ → ℕ → ℝ
  τ : Option κ → ℕ → ℝ
  e : Option κ → κ → ℝ
  e' : Option κ → ℕ → κ → ℝ
  ehat : Option κ → ℝ

namespace Sys

variable {κ : Type} [Fintype κ] (s : Sys κ)

/-- `D^{≤i}(a,K)`. -/
def Dle (a : Option κ) (K : κ) (i : ℕ) : ℝ := ∑ i' ∈ Icc 1 i, ∑ j ∈ Icc 1 s.N, s.D a K i' j

/-- `λ^i(a)`. -/
def lam (a : Option κ) (i : ℕ) : ℝ := ∑ K, s.m K * s.Dle a K i

/-- `S(a,K;i,j)`. -/
def S (a : Option κ) (K : κ) (i j : ℕ) : ℝ :=
  ∑ Z, s.m Z * (s.Dle a Z i * s.H (some K) Z j + s.Dle (some K) Z j * s.H a Z i)

/-- `U^i(a,K)`: the hits of `K` by the plays of `a` in the cell `i`. -/
def U (a : Option κ) (K : κ) (i : ℕ) : ℝ :=
  ∑ L, ∑ j ∈ Icc 1 s.N, s.m L * s.D a L i j * s.Dle (some L) K (j - 1)

/-- `ρ^{ij}(a,K)`. -/
noncomputable def rho (hb : ℝ → ℝ) (η : ℝ) (a : Option κ) (K : κ) (i j : ℕ) : ℝ :=
  max (1 - s.S a K i j) (max (hb (s.lam a i)) η)

/-- The cells `i` of `a` and `j` of `K` are compatible: both clocks can be in these cells at the same time. -/
def Compat (a : Option κ) (K : κ) (i j : ℕ) : Prop :=
  s.τ a (i - 1) ≤ s.τ (some K) j + 1 / s.R ∧ s.τ (some K) (j - 1) ≤ s.τ a i + 1 / s.R

/-- The requirements (S1)-(S5) of Definition 8, with the parameter `μ`. -/
structure Ok (β C₀ η : ℝ) (hb : ℝ → ℝ) (μ : ℝ) : Prop where
  R_pos : 0 < s.R
  m_pos : ∀ K, 0 < s.m K
  sum_m : ∑ K, s.m K = 1
  D_nonneg : ∀ a K i j, 0 ≤ s.D a K i j
  H_nonneg : ∀ a K i, 0 ≤ s.H a K i
  H_le_one : ∀ a K i, s.H a K i ≤ 1
  H_zero : ∀ a K, s.H a K 0 = 1
  τ_zero : ∀ a, s.τ a 0 = 0
  /-- (S1) -/
  D_le : ∀ a K, s.Dle a K s.N ≤ C₀
  H_anti : ∀ a K, Antitone (s.H a K)
  D_cell : ∀ a, ∀ i ∈ Icc 1 s.N, ∑ K, s.m K * (s.Dle a K i - s.Dle a K (i - 1)) ≤ (C₀ + 2) / s.R
  H_cell : ∀ a, ∀ i ∈ Icc 1 s.N, ∑ K, s.m K * (s.H a K (i - 1) - s.H a K i) ≤ (C₀ + 2) / s.R
  /-- (S2) -/
  τ_mono : ∀ a, ∀ i ∈ Icc 1 s.N, s.τ a (i - 1) ≤ s.τ a i
  τ_step : ∀ a, ∀ i ∈ Icc 1 s.N, s.τ a i ≤ s.τ a (i - 1) + 2 / s.R
  compat : ∀ a K, ∀ i ∈ Icc 1 s.N, ∀ j ∈ Icc 1 s.N, 0 < s.D a K i j → s.Compat a K i j
  /-- (S3) -/
  s3 : ∀ a K, ∀ i ∈ Icc 1 s.N, s.H a K i ≤
    1 - β * ∑ i' ∈ Icc 1 i, ∑ j ∈ Icc 1 s.N, s.rho hb η a K i' j * s.D a K i' j
      - β * ∑ i' ∈ Icc 1 i, s.H a K i' * s.U a K i' + s.e a K
  /-- (S4) -/
  s4 : ∀ a K, ∀ i ∈ Icc 1 s.N, ∀ j ≤ s.N, s.τ (some K) j ≤ s.τ a i + 5 / s.R →
    s.H a K i ≤ Real.exp (-β * ∑ Z, s.m Z * (s.Dle a Z i * s.Dle (some K) Z j)) + s.e' a i K
  /-- (S5) -/
  e_nonneg : ∀ a K, 0 ≤ s.e a K
  e'_nonneg : ∀ a i K, 0 ≤ s.e' a i K
  e_le : ∀ a, ∀ i ∈ Icc 1 s.N, ∑ K, s.m K * s.e a K + ∑ K, s.m K * s.e' a i K ≤ s.ehat a
  ehat_nonneg : ∀ a, 0 ≤ s.ehat a
  ehat_star : s.ehat none ≤ μ
  ehat_sum : ∑ A, s.m A * s.ehat (some A) ≤ μ

end Sys

end TriangleGame
