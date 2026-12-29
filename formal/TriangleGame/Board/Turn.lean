module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Turns, plays, tests

A turn consists of Maker's pair `m`, the free claims `free`, all claims `cl` of Breaker, and the claims `pre` that
he makes before the services at the end of the turn (steps (1)-(5) of the strategy). A play is a
sequence of turns; after the end of the game its values have no meaning. `opn B P t` is the set of the pairs
of the board `B` that are open at the start of turn `t`.
-/

@[expose] public section

open Finset

namespace TriangleGame

structure Turn (E : Type*) where
  m : E
  free : Finset E
  cl : Finset E
  pre : Finset E

abbrev Course (E : Type*) := ℕ → Turn E

variable {E : Type*} [DecidableEq E]

/-- The pairs that are closed at the start of turn `t`. -/
def closedAt (P : Course E) (t : ℕ) : Finset E :=
  (range t).biUnion fun s => insert (P s).m (P s).cl

/-- The pairs of the board that are open at the start of turn `t`. -/
def opn (B : Finset E) (P : Course E) (t : ℕ) : Finset E := B \ closedAt P t

/-- The first `T` turns are played by the rules (without a bound on the number of claims). -/
structure Legal (B : Finset E) (P : Course E) (T : ℕ) : Prop where
  maker_mem : ∀ t < T, (P t).m ∈ opn B P t
  free_sub : ∀ t < T, (P t).free ⊆ (P t).cl
  cl_sub : ∀ t < T, (P t).cl ⊆ (opn B P t).erase (P t).m

/-- A function of the time is adapted if its value at time `t` depends only on the turns before `t`. -/
def Adapted {α : Type*} (F : Course E → ℕ → α) : Prop :=
  ∀ P P' t, (∀ s < t, P s = P' s) → F P t = F P' t

/-- A test: a function on the pairs for every time of every course of the game. -/
abbrev Test (E : Type*) := Course E → ℕ → E → ℝ

/-- The movement of `F` in turn `s`: the largest change on a pair that is open after this turn. -/
noncomputable def mov (B : Finset E) (P : Course E) (F : Test E) (s : ℕ) : ℝ :=
  if h : (opn B P (s + 1)).Nonempty then
    (opn B P (s + 1)).sup' h fun e => |F P (s + 1) e - F P s e| else 0

/-- `V_F`. -/
noncomputable def Vsum (B : Finset E) (P : Course E) (F : Test E) (t : ℕ) : ℝ :=
  ∑ s ∈ range t, mov B P F s

/-- `A_F`. -/
noncomputable def Asum (P : Course E) (F : Test E) (t : ℕ) : ℝ :=
  ∑ s ∈ range t, (∑ e ∈ (P s).free, |F P s e| + (P s).free.card * |F P s (P s).m|)

/-- The weight of the free claims of a turn: `n / (q f)`. -/
noncomputable def gw (n q : ℕ) (P : Course E) (s : ℕ) : ℝ := (n : ℝ) / (q * (P s).free.card)

/-- `err_F` of the calibration theorem, for a test of weight `w`. -/
noncomputable def errF (j q : ℕ) (w : ℝ) (B : Finset E) (P : Course E) (F : Test E) (t : ℕ) : ℝ :=
  (j : ℝ) ^ 2 * q * Real.log (2 / w) + 24 / j * Asum P F t + 2 * j * q * Vsum B P F t

/-- The free claims imitate Maker's plays in the test `F` up to time `t`: the two inequalities of the
calibration theorem. -/
structure Calib (j n q : ℕ) (C₀ w : ℝ) (B : Finset E) (P : Course E) (F : Test E) (t : ℕ) : Prop where
  c1 : |∑ s ∈ range t, (∑ e ∈ (P s).free, F P s e - (P s).free.card * F P s (P s).m)|
    ≤ errF j q w B P F t
  c2 : |∑ s ∈ range t, (gw n q P s * ∑ e ∈ (P s).free, F P s e - (n : ℝ) / q * F P s (P s).m)|
    ≤ C₀ * errF j q w B P F t

end TriangleGame
