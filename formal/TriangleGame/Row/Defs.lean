module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Rows (Part I of the shorter proof)

The definition of a row with (R1)-(R3) and the statement of the inequality for two rows, for a finite
probability space `Ω` with weights `m`. The play at level `t` has the partner `k t`; `E t` and `G t` are the
densities `D` and `H` of the partner at this moment. The last state of a row `r` is `(r.D m r.x, r.H r.x)`.

`h` is a parameter. The text uses `h x = x (1 - x) / 2`.
-/

@[expose] public section

open MeasureTheory Set

namespace TriangleGame

variable {Ω : Type*} [Fintype Ω]

/-- The mean of `u v` with respect to the weights `m`. -/
def ip (m u v : Ω → ℝ) : ℝ := ∑ ω, m ω * (u ω * v ω)

/-- The mean of `u` with respect to the weights `m`. -/
def mean (m u : Ω → ℝ) : ℝ := ∑ ω, m ω * u ω

/-- The data of a row of level `x`. Only the values at levels `0 ≤ t ≤ x` matter. -/
structure Row (Ω : Type*) where
  x : ℝ
  k : ℝ → Ω
  E : ℝ → Ω → ℝ
  G : ℝ → Ω → ℝ
  H : ℝ → Ω → ℝ

namespace Row

variable [DecidableEq Ω]

/-- (R1): the density of the partners up to level `t`. -/
noncomputable def D (m : Ω → ℝ) (r : Row Ω) (t : ℝ) (ω : Ω) : ℝ :=
  (∫ s in (0 : ℝ)..t, if r.k s = ω then (1 : ℝ) else 0) / m ω

noncomputable def A (m : Ω → ℝ) (r : Row Ω) (t : ℝ) : ℝ := ip m (r.D m t) (r.G t)

noncomputable def C (m : Ω → ℝ) (r : Row Ω) (t : ℝ) : ℝ := ip m (r.E t) (r.H t)

noncomputable def rho (h : ℝ → ℝ) (m : Ω → ℝ) (r : Row Ω) (t : ℝ) : ℝ :=
  max (1 - r.A m t - r.C m t) (h t)

/-- The density of the free claims up to level `t`. -/
noncomputable def free (h : ℝ → ℝ) (m : Ω → ℝ) (r : Row Ω) (t : ℝ) (ω : Ω) : ℝ :=
  (∫ s in (0 : ℝ)..t, if r.k s = ω then 2 * r.rho h m s else 0) / m ω

/-- The number of hits up to level `t`, counted on the pairs that are still open. -/
noncomputable def hits (r : Row Ω) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..t, 2 * r.E s ω * r.H s ω

/-- A row with (R1) and (R2). -/
structure Valid (h : ℝ → ℝ) (m : Ω → ℝ) (r : Row Ω) : Prop where
  x_nonneg : 0 ≤ r.x
  x_le_one : r.x ≤ 1
  meas_k : ∀ ω, MeasurableSet {t | r.k t = ω}
  meas_E : ∀ ω, Measurable fun t => r.E t ω
  meas_G : ∀ ω, Measurable fun t => r.G t ω
  meas_H : ∀ ω, Measurable fun t => r.H t ω
  E_nonneg : ∀ t ω, 0 ≤ r.E t ω
  E_bdd : ∃ B, ∀ t ω, r.E t ω ≤ B
  G_nonneg : ∀ t ω, 0 ≤ r.G t ω
  G_le_one : ∀ t ω, r.G t ω ≤ 1
  H_nonneg : ∀ t ω, 0 ≤ r.H t ω
  H_le_one : ∀ t ω, r.H t ω ≤ 1
  H_anti : ∀ ω, AntitoneOn (fun t => r.H t ω) (Icc 0 r.x)
  r2 : ∀ t ∈ Icc 0 r.x, ∀ ω, r.H t ω ≤ 1 - r.free h m t ω - r.hits t ω

/-- A row with (R1), (R2) and (R3). -/
structure IsRow (h : ℝ → ℝ) (m : Ω → ℝ) (r : Row Ω) : Prop extends Valid h m r where
  partner : ∀ t ∈ Ico 0 r.x, ∃ r' : Row Ω, Valid h m r' ∧ r.E t = r'.D m r'.x ∧ r.G t = r'.H r'.x
  r3 : ∀ t ∈ Ico 0 r.x, ∀ s ∈ Ico 0 t, r.G t (r.k s) ≤ Real.exp (-2 * ip m (r.E s) (r.E t))

/-- One half of (R4), for the rows `a` and `b` at the same moment. -/
def Closes (m : Ω → ℝ) (a b : Row Ω) : Prop :=
  ∀ t ∈ Ico 0 a.x, b.H b.x (a.k t) ≤ Real.exp (-2 * ip m (b.D m b.x) (a.E t))

/-- The number `S` of two rows at their last states. -/
noncomputable def S (m : Ω → ℝ) (a b : Row Ω) : ℝ :=
  ip m (a.D m a.x) (b.H b.x) + ip m (b.D m b.x) (a.H a.x)

end Row

/-- Theorem 2 of the text (`A:main`) for finite `Ω`, as a property of the function `h`. -/
def RowTheorem (h : ℝ → ℝ) : Prop :=
  ∀ ζ > 0, ∃ δ > 0, ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (m : Ω → ℝ), (∀ ω, 0 < m ω) →
    ∑ ω, m ω = 1 → ∀ a b : Row Ω, a.IsRow h m → b.IsRow h m → Row.Closes m a b → Row.Closes m b a →
    ζ ^ 2 ≤ mean m (a.H a.x) → ζ ^ 2 ≤ mean m (b.H b.x) →
    max (h a.x) (h b.x) + δ ≤ 1 - Row.S m a b

/-- The function `h` of the text. -/
noncomputable def hfun (x : ℝ) : ℝ := x * (1 - x) / 2

end TriangleGame
